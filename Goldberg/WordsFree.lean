import Goldberg.Words

/-! Free words and cyclic normalization for the trace-14 classification.
Powers with integer exponents present the free group on A and B by
combining adjacent powers of the same generator and deleting zero powers.
Cyclic equivalence additionally allows moving a prefix to the end. -/
namespace Goldberg.Words

structure Run where
  isA : Bool
  power : Int
  deriving DecidableEq, Repr

abbrev Runs := List Run

/-- Equality using only same-generator power laws; each move can be
performed inside any word. -/
inductive FreeEq : Runs → Runs → Prop
  | refl (u) : FreeEq u u
  | symm {u v} : FreeEq u v → FreeEq v u
  | trans {u v t} : FreeEq u v → FreeEq v t → FreeEq u t
  | cons (s) {u v} : FreeEq u v → FreeEq (s :: u) (s :: v)
  | zero (g v) : FreeEq (⟨g,0⟩ :: v) v
  | join (g x y v) : FreeEq (⟨g,x⟩ :: ⟨g,y⟩ :: v) (⟨g,x+y⟩ :: v)

inductive CyclicEq : Runs → Runs → Prop
  | free {u v} : FreeEq u v → CyclicEq u v
  | rotate (u v) : CyclicEq (u ++ v) (v ++ u)
  | trans {u v t} : CyclicEq u v → CyclicEq v t → CyclicEq u t

def runs : Bool → Word → Runs
  | _, [] => []
  | g, s :: t => ⟨g,s.exponent⟩ :: runs (!g) t

private theorem signedPower (e : Int) (h : e ≠ 0) : ∃ s : Syllable, s.exponent = e := by
  cases e with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ n => exact ⟨⟨true,n⟩,rfl⟩
  | negSucc n => exact ⟨⟨false,n⟩, by simp [Syllable.exponent]; omega⟩

/-- Combine adjacent powers and remove zero powers until generators alternate. -/
theorem linear_normal_form (u : Runs) :
    ∃ g w, FreeEq u (runs g w) ∧ w.length ≤ u.length := by
  induction u with
  | nil => exact ⟨true,[],.refl _,by decide⟩
  | cons r t ih =>
    obtain ⟨g,w,eqt,hlen⟩ := ih
    rcases r with ⟨a,e⟩
    by_cases hz : e = 0
    · subst e
      exact ⟨g,w,(FreeEq.zero a t).trans eqt, by simp; omega⟩
    obtain ⟨s,hs⟩ := signedPower e hz
    subst e
    have lifted := FreeEq.cons ⟨a,s.exponent⟩ eqt
    cases w with
    | nil => exact ⟨a,[s],lifted, by simp⟩
    | cons h v =>
      by_cases hg : a = g
      · subst a
        have joined := lifted.trans (FreeEq.join g s.exponent h.exponent (runs (!g) v))
        by_cases he : s.exponent + h.exponent = 0
        · rw [he] at joined
          exact ⟨!g,v,joined.trans (.zero _ _), by simp at *; omega⟩
        · obtain ⟨j,hj⟩ := signedPower _ he
          exact ⟨g,j::v,by simpa [runs,hj] using joined, by simp at *; omega⟩
      · have hne : (!a) = g := by cases a <;> cases g <;> simp_all
        exact ⟨a,s::h::v,by simpa only [runs,hne] using lifted, by simp at *; omega⟩

def evalRun (r : Run) := if r.isA then powA r.power else powB r.power
def runMatrix : Runs → ZMatrix
  | [] => ZMatrix.one
  | r :: t => (evalRun r).mul (runMatrix t)

def runSums : Runs → Int × Int
  | [] => (0,0)
  | ⟨true,e⟩ :: t => (e + (runSums t).1, (runSums t).2)
  | ⟨false,e⟩ :: t => ((runSums t).1, e + (runSums t).2)

private theorem z_assoc (X Y Z : ZMatrix) : (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  cases X; cases Y; cases Z
  simp [ZMatrix.mul] <;> grind

private theorem z_one (X : ZMatrix) : ZMatrix.one.mul X = X := by simp [ZMatrix.one,ZMatrix.mul]
private theorem z_rone (X : ZMatrix) : X.mul ZMatrix.one = X := by simp [ZMatrix.one,ZMatrix.mul]

theorem FreeEq.invariants {u v} (h : FreeEq u v) :
    runMatrix u = runMatrix v ∧ runSums u = runSums v := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1, ih.2.trans jh.2⟩
  | cons s _ ih =>
    rcases s with ⟨g,e⟩
    cases g <;> simp [runMatrix,runSums,ih.1,ih.2]
  | zero g t =>
    cases g <;> simp [runMatrix,evalRun,powA,powB,runSums,ZMatrix.mul]
  | join g x y t =>
    cases g <;> simp [runMatrix,evalRun,powA,powB,runSums,ZMatrix.mul] <;> grind

private theorem matrix_append (u v : Runs) :
    runMatrix (u++v) = (runMatrix u).mul (runMatrix v) := by
  induction u with
  | nil => simp [runMatrix,z_one]
  | cons h t ih => simp [runMatrix,ih,z_assoc]

private theorem sums_append (u v : Runs) : runSums (u++v) =
    ((runSums u).1 + (runSums v).1, (runSums u).2 + (runSums v).2) := by
  induction u with
  | nil => simp [runSums]
  | cons h t ih => rcases h with ⟨g,e⟩; cases g <;> simp [runSums,ih,Int.add_assoc]

theorem CyclicEq.invariants {u v} (h : CyclicEq u v) :
    (runMatrix u).trace = (runMatrix v).trace ∧ runSums u = runSums v := by
  induction h with
  | free hf => exact ⟨congrArg ZMatrix.trace hf.invariants.1,hf.invariants.2⟩
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩
  | rotate p q =>
    simp [matrix_append,sums_append,ZMatrix.trace,ZMatrix.mul]
    grind

private theorem runMatrix_runs (g : Bool) (w : Word) : runMatrix (runs g w) = evaluate g w := by
  induction w generalizing g with
  | nil => rfl
  | cons s t ih => simp [runMatrix,runs,evaluate,evalRun,ih]

private theorem runSums_runs (g : Bool) (w : Word) : runSums (runs g w) =
    (if g then sums w else ((sums w).2,(sums w).1)) := by
  induction w generalizing g with
  | nil => cases g <;> rfl
  | cons s t ih => cases g <;> simp [runSums,runs,sums,ih,Int.add_comm]


private theorem runs_length (g : Bool) (w : Word) : (runs g w).length = w.length := by
  induction w generalizing g with
  | nil => rfl
  | cons s t ih => simp [runs,ih]

private theorem runs_append (g : Bool) (u v : Word) :
    runs g (u++v) = runs g u ++ runs (if u.length % 2 = 0 then g else !g) v := by
  induction u generalizing g with
  | nil => simp [runs]
  | cons s t ih =>
    simp only [List.cons_append, runs, ih, List.length_cons]
    by_cases h : t.length % 2 = 0
    · have hn : (t.length+1) % 2 ≠ 0 := by omega
      simp [h,hn]
    · have he : (t.length+1) % 2 = 0 := by omega
      simp [h,he]

private theorem FreeEq.prefix (p : Runs) {u v : Runs} (h : FreeEq u v) :
    FreeEq (p++u) (p++v) := by
  induction p with
  | nil => exact h
  | cons s t ih => exact .cons s ih

private theorem rotate_even (g : Bool) (s : Syllable) (t : Word)
    (he : (s::t).length % 2 = 0) :
    ∃ w, w.length % 2 = 0 ∧ CyclicEq (runs g (s::t)) (runs true w) := by
  cases g with
  | true => exact ⟨_,he,.free (.refl _)⟩
  | false =>
    have ho : t.length % 2 ≠ 0 := by simp at he; omega
    refine ⟨t++[s],by simpa using he,?_⟩
    simpa [runs,runs_append,ho] using CyclicEq.rotate [⟨false,s.exponent⟩] (runs true t)

private theorem shorten_odd (g : Bool) (s t : Syllable) (v : Word)
    (ho : (s::(v++[t])).length % 2 ≠ 0) :
    ∃ u, CyclicEq (runs g (s::(v++[t]))) u ∧ u.length < (s::(v++[t])).length := by
  have hv : v.length % 2 ≠ 0 := by simp at ho; omega
  let p := runs (!g) v
  let a : Run := ⟨g,s.exponent⟩
  let b : Run := ⟨g,t.exponent⟩
  have rot := CyclicEq.rotate [a] (p++[b])
  have join := FreeEq.prefix p (FreeEq.join g t.exponent s.exponent [])
  refine ⟨p++[⟨g,t.exponent+s.exponent⟩],?_,?_⟩
  · apply CyclicEq.trans _ (.free join)
    simpa [runs,runs_append,hv,p,a,b,List.append_assoc] using rot
  · simp [p,runs_length]

/-- Every power word with the prescribed winding counts is cyclically
equivalent to a word with even length, alternating from A. -/
theorem cyclic_normal_form (u : Runs) (horder : (runSums u).1 > (runSums u).2)
    (hpos : 0 < (runSums u).2) :
    ∃ w, w.length % 2 = 0 ∧ CyclicEq u (runs true w) := by
  obtain ⟨g,w,eqt,hlen⟩ := linear_normal_form u
  have same := eqt.invariants.2
  rw [same] at horder hpos
  cases w with
  | nil => simp [runs,runSums] at hpos
  | cons s t =>
    by_cases he : (s::t).length % 2 = 0
    · obtain ⟨v,hv,rot⟩ := rotate_even g s t he
      exact ⟨v,hv,(CyclicEq.free eqt).trans rot⟩
    rcases List.eq_nil_or_concat t with h | ⟨v,b,h⟩
    · subst t
      cases g <;> simp [runs,runSums] at hpos horder <;> omega
    · rw [List.concat_eq_append] at h
      subst t
      obtain ⟨u',rot,lt⟩ := shorten_odd g s b v he
      have inv := rot.invariants.2
      rw [inv] at hpos horder
      obtain ⟨z,hz,ih⟩ := cyclic_normal_form u' horder hpos
      exact ⟨z,hz,(CyclicEq.free eqt).trans (rot.trans ih)⟩
termination_by u.length
decreasing_by omega

private theorem rotation_runs (v : Word) {k : Nat} (he : v.length % 2 = 0)
    (hk : k % 2 = 0) (hle : k ≤ v.length) :
    CyclicEq (runs true (v.drop k ++ v.take k)) (runs true v) := by
  have htake : (v.take k).length = k := by simp [List.length_take,Nat.min_eq_left hle]
  have hdrop : (v.drop k).length % 2 = 0 := by simp; omega
  have hv : runs true v = runs true (v.take k) ++ runs true (v.drop k) := by
    calc
      runs true v = runs true (v.take k ++ v.drop k) := by simp
      _ = _ := by rw [runs_append,htake]; simp only [hk,↓reduceIte]
  rw [hv,runs_append]
  simpa only [hdrop,↓reduceIte] using CyclicEq.rotate (runs true (v.drop k)) (runs true (v.take k))

/-- Free-word form of the classification. Powers may have arbitrary signs
and need not be freely or cyclically reduced in the input. -/
theorem classified_runs {u : Runs}
    (horder : (runSums u).1 > (runSums u).2) (hpos : 0 < (runSums u).2)
    (ht : (runMatrix u).trace.natAbs ≤ 14) :
    ∃ v ∈ fiveWords, CyclicEq u (runs true v) := by
  obtain ⟨w,hp,eqw⟩ := cyclic_normal_form u horder hpos
  have ⟨hm,hs⟩ := eqw.invariants
  rw [hm,runMatrix_runs] at ht
  rw [hs,runSums_runs] at horder hpos
  obtain ⟨v,hv,j,hw⟩ := classified_of_absTrace hp horder hpos ht
  refine ⟨v,hv,eqw.trans ?_⟩
  subst w
  have lengths : v.length = 2 ∨ v.length = 4 ∨ v.length = 6 := by
    have h := hv
    simp [fiveWords] at h
    rcases h with h|h|h|h|h <;> subst v <;> decide
  have he : v.length % 2 = 0 := by omega
  have hnontriv : ¬ v.length ≤ 1 := by omega
  let k := (2*j) % v.length
  have hle : k ≤ v.length := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have hk : k % 2 = 0 := by
    have hdiv : 2 ∣ v.length := Nat.dvd_of_mod_eq_zero he
    have hd : 2 ∣ 2*j := ⟨j,rfl⟩
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff hdiv).mpr hd)
  simpa only [List.rotateLeft,hnontriv,↓reduceIte,k] using rotation_runs v he hk hle


def ZMatrix.determinant (X : ZMatrix) : Int := X.a * X.d - X.b * X.c

theorem runMatrix_det_one (u : Runs) : (runMatrix u).determinant = 1 := by
  induction u with
  | nil => decide
  | cons r u ih =>
    rcases r with ⟨g,e⟩
    cases g <;>
      simp [runMatrix,evalRun,powA,powB,ZMatrix.determinant,ZMatrix.mul] at * <;> grind


/-- Every lift obtained from the standard A and B powers has diagonal
entries equal to one modulo four and even off-diagonal entries. -/
theorem runMatrix_congruences (u : Runs) :
    ∃ A B C D : Int, (runMatrix u).a = 4*A+1 ∧ (runMatrix u).b = 2*B ∧
      (runMatrix u).c = 2*C ∧ (runMatrix u).d = 4*D+1 := by
  induction u with
  | nil => exact ⟨0,0,0,0,rfl,rfl,rfl,rfl⟩
  | cons r u ih =>
    obtain ⟨A,B,C,D,ha,hb,hc,hd⟩ := ih
    rcases r with ⟨g,e⟩
    cases g with
    | true =>
      refine ⟨A+e*C,B+e*(4*D+1),C,D,?_⟩
      simp [runMatrix,evalRun,powA,ZMatrix.mul,ha,hb,hc,hd] <;> grind
    | false =>
      refine ⟨A,B,C-e*(4*A+1),D-e*B,?_⟩
      simp [runMatrix,evalRun,powB,ZMatrix.mul,ha,hb,hc,hd] <;> grind

theorem runMatrix_trace_mod_four (u : Runs) : (runMatrix u).trace % 4 = 2 := by
  obtain ⟨A,_,_,D,ha,_,_,hd⟩ := runMatrix_congruences u
  simp only [ZMatrix.trace,ha,hd]
  omega

theorem trace_le_fourteen {u : Runs} (h : (runMatrix u).trace.natAbs < 18) :
    (runMatrix u).trace.natAbs ≤ 14 := by
  have hm := runMatrix_trace_mod_four u
  generalize (runMatrix u).trace = t at *
  cases t <;> omega


/-- Each representative's pair of exponent sums and its signed matrix trace,
in the order appearing in the manuscript. -/
theorem five_profiles :
    fiveWords.map (fun w => (sums w, (evaluate true w).trace)) =
      [((2,1),-6), ((3,1),-10), ((3,2),10), ((4,1),-14), ((4,3),-14)] := by decide


/-- The normalized winding data alone force hyperbolicity, before one
uses the annulus to bound the trace from above. -/
theorem six_le_absTrace {u : Runs}
    (horder : (runSums u).1 > (runSums u).2) (hpos : 0 < (runSums u).2) :
    6 ≤ (runMatrix u).trace.natAbs := by
  by_cases ht : (runMatrix u).trace.natAbs ≤ 14
  · obtain ⟨v,hv,eqv⟩ := classified_runs horder hpos ht
    rw [eqv.invariants.1,runMatrix_runs]
    simp [fiveWords] at hv
    rcases hv with h|h|h|h|h <;> subst v <;> decide
  · omega


/-- Once the two trace-14 cases have been excluded, only the first three
classes remain. -/
theorem classified_runs_below_fourteen {u : Runs}
    (horder : (runSums u).1 > (runSums u).2) (hpos : 0 < (runSums u).2)
    (ht : (runMatrix u).trace.natAbs < 14) :
    ∃ v ∈ fiveWords.take 3, CyclicEq u (runs true v) := by
  obtain ⟨v,hv,hh⟩ := classified_runs horder hpos (Nat.le_of_lt ht)
  refine ⟨v,?_,hh⟩
  have htr := hh.invariants.1
  rw [htr,runMatrix_runs] at ht
  simp [fiveWords] at hv
  rcases hv with h|h|h|h|h <;> subst v
  all_goals first | decide | exfalso; revert ht; decide


/-- The four letters in the usual signed alphabet for the free group. -/
structure Letter where
  isA : Bool
  positive : Bool
  deriving DecidableEq, Repr

def Letter.inverse (x : Letter) : Letter := ⟨x.isA,!x.positive⟩

def lettersOfRun (r : Run) : List Letter :=
  List.replicate r.power.natAbs ⟨r.isA, decide (0 ≤ r.power)⟩

def expandRuns (u : Runs) : List Letter := u.flatMap lettersOfRun

def Letter.asRun (x : Letter) : Run := ⟨x.isA, if x.positive then 1 else -1⟩

/-- Ordinary free equality generated by adjacent inverse cancellation. -/
inductive LetterEq : List Letter → List Letter → Prop
  | refl (w) : LetterEq w w
  | symm {u v} : LetterEq u v → LetterEq v u
  | trans {u v t} : LetterEq u v → LetterEq v t → LetterEq u t
  | cons (x) {u v} : LetterEq u v → LetterEq (x::u) (x::v)
  | cancel (x u) : LetterEq (x :: x.inverse :: u) u

/-- Free conjugacy generated by free equality and cyclic permutation. -/
inductive LetterConjugate : List Letter → List Letter → Prop
  | free {u v} : LetterEq u v → LetterConjugate u v
  | rotate (u v) : LetterConjugate (u++v) (v++u)
  | trans {u v t} : LetterConjugate u v → LetterConjugate v t → LetterConjugate u t

private theorem LetterEq.prefix (u : List Letter) {v w} (h : LetterEq v w) :
    LetterEq (u++v) (u++w) := by
  induction u with
  | nil => exact h
  | cons x u ih => exact .cons x ih

private theorem LetterEq.suffix {u v} (h : LetterEq u v) (w : List Letter) :
    LetterEq (u++w) (v++w) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact ih.trans jh
  | cons x _ ih => exact .cons x ih
  | cancel x u => exact .cancel x (u++w)

private theorem rep_add (x : Letter) (n m : Nat) :
    List.replicate (n+m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add]; exact congrArg (x :: ·) ih

private theorem rep_succ_right (x : Letter) (n : Nat) :
    List.replicate (n+1) x = List.replicate n x ++ [x] := by simpa using rep_add x n 1

private theorem cancel_replicates (x : Letter) (n : Nat) :
    LetterEq (List.replicate n x ++ List.replicate n x.inverse) [] := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [List.replicate_succ, rep_succ_right x.inverse n]
    have hh := LetterEq.cons x (ih.suffix [x.inverse])
    exact (by simpa [List.append_assoc] using hh.trans (LetterEq.cancel x []))

private theorem cancel_diff (x : Letter) (n m : Nat) :
    LetterEq (List.replicate n x ++ List.replicate m x.inverse)
      (if m ≤ n then List.replicate (n-m) x else List.replicate (m-n) x.inverse) := by
  by_cases h : m ≤ n
  · simp only [h,↓reduceIte]
    have eqn : n = (n-m)+m := by omega
    have hh := LetterEq.prefix (List.replicate (n-m) x) (cancel_replicates x m)
    simpa [←List.append_assoc,←rep_add,←eqn] using hh
  · simp only [h,↓reduceIte]
    have eqm : m = n+(m-n) := by omega
    have hh := (cancel_replicates x n).suffix (List.replicate (m-n) x.inverse)
    simpa [List.append_assoc,←rep_add,←eqm] using hh

private theorem expand_pos (g : Bool) (n : Nat) :
    lettersOfRun ⟨g,(n : Int)⟩ = List.replicate n ⟨g,true⟩ := by
  simp [lettersOfRun]

private theorem expand_neg (g : Bool) (n : Nat) :
    lettersOfRun ⟨g,-(n : Int)⟩ = List.replicate n ⟨g,false⟩ := by
  cases n <;> rfl

private theorem expand_join (g : Bool) (e f : Int) :
    LetterEq (lettersOfRun ⟨g,e⟩ ++ lettersOfRun ⟨g,f⟩) (lettersOfRun ⟨g,e+f⟩) := by
  cases e <;> cases f
  case ofNat.ofNat n m =>
    change LetterEq (lettersOfRun ⟨g,(n : Int)⟩ ++ lettersOfRun ⟨g,(m : Int)⟩)
      (lettersOfRun ⟨g,((n+m : Nat) : Int)⟩)
    rw [expand_pos,expand_pos,expand_pos,rep_add (⟨g,true⟩ : Letter) n m]
    exact .refl _
  case negSucc.negSucc n m =>
    have e : Int.negSucc n = -((n+1 : Nat) : Int) := by omega
    have f : Int.negSucc m = -((m+1 : Nat) : Int) := by omega
    have h : Int.negSucc n + Int.negSucc m = -((n+1+(m+1) : Nat) : Int) := by omega
    rw [h,e,f,expand_neg,expand_neg,expand_neg,rep_add (⟨g,false⟩ : Letter) (n+1) (m+1)]
    exact .refl _
  case ofNat.negSucc n m =>
    change LetterEq (lettersOfRun ⟨g,(n : Int)⟩ ++ lettersOfRun ⟨g,Int.negSucc m⟩)
      (lettersOfRun ⟨g,(n : Int) + Int.negSucc m⟩)
    have f : Int.negSucc m = -((m+1 : Nat) : Int) := by omega
    have h := cancel_diff (⟨g,true⟩ : Letter) n (m+1)
    by_cases hm : m+1 ≤ n
    · have he : ((n : Int) + Int.negSucc m) = ((n-(m+1) : Nat) : Int) := by omega
      rw [he,f,expand_pos,expand_neg,expand_pos]
      simpa [hm,Letter.inverse] using h
    · have he : ((n : Int) + Int.negSucc m) = -((m+1-n : Nat) : Int) := by omega
      rw [he,f,expand_pos,expand_neg,expand_neg]
      simpa [hm,Letter.inverse] using h
  case negSucc.ofNat n m =>
    change LetterEq (lettersOfRun ⟨g,Int.negSucc n⟩ ++ lettersOfRun ⟨g,(m : Int)⟩)
      (lettersOfRun ⟨g,Int.negSucc n + (m : Int)⟩)
    have e : Int.negSucc n = -((n+1 : Nat) : Int) := by omega
    have h := cancel_diff (⟨g,false⟩ : Letter) (n+1) m
    by_cases hm : m ≤ n+1
    · have he : (Int.negSucc n + (m : Int)) = -((n+1-m : Nat) : Int) := by omega
      rw [he,e,expand_neg,expand_pos,expand_neg]
      simpa [hm,Letter.inverse] using h
    · have he : (Int.negSucc n + (m : Int)) = ((m-(n+1) : Nat) : Int) := by omega
      rw [he,e,expand_neg,expand_pos,expand_pos]
      simpa [hm,Letter.inverse] using h

theorem FreeEq.expand {u v} (h : FreeEq u v) : LetterEq (expandRuns u) (expandRuns v) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact ih.trans jh
  | cons x _ ih => exact LetterEq.prefix (lettersOfRun x) ih
  | zero g t => exact .refl _
  | join g e f t =>
    simpa [expandRuns,List.append_assoc] using (expand_join g e f).suffix (expandRuns t)

theorem CyclicEq.expand {u v} (h : CyclicEq u v) :
    LetterConjugate (expandRuns u) (expandRuns v) := by
  induction h with
  | free hf => exact .free hf.expand
  | rotate u v => simpa [expandRuns] using LetterConjugate.rotate (expandRuns u) (expandRuns v)
  | trans _ _ ih jh => exact ih.trans jh

private theorem expand_letters (w : List Letter) : expandRuns (w.map Letter.asRun) = w := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨g,p⟩
    cases p <;> change _ ++ expandRuns (List.map Letter.asRun t) = _
            <;> rw [ih] <;> rfl

/-- The trace-14 theorem for arbitrary raw signed-letter words, with only
adjacent inverse insertions/deletions and cyclic permutations as moves. -/
theorem classified_letters (w : List Letter)
    (horder : (runSums (w.map Letter.asRun)).1 > (runSums (w.map Letter.asRun)).2)
    (hpos : 0 < (runSums (w.map Letter.asRun)).2)
    (ht : (runMatrix (w.map Letter.asRun)).trace.natAbs ≤ 14) :
    ∃ v ∈ fiveWords, LetterConjugate w (expandRuns (runs true v)) := by
  obtain ⟨v,hv,hh⟩ := classified_runs horder hpos ht
  exact ⟨v,hv,by simpa only [expand_letters] using hh.expand⟩

end Goldberg.Words
