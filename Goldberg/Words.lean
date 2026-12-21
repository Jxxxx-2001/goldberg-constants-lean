import Std

/-! Alternating powers in the outer monodromy word.
A syllable records its sign and the excess of its absolute exponent over one.
Positions alternate between the A and B generators. -/
namespace Goldberg.Words

structure Syllable where
  pos : Bool
  excess : Nat
  deriving Repr, DecidableEq

abbrev Word := List Syllable

def Syllable.exponent (s : Syllable) : Int :=
  if s.pos then (s.excess : Int) + 1 else -((s.excess : Int) + 1)

structure Matrix where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, DecidableEq

def Matrix.trace (M : Matrix) := M.a + M.d

def Matrix.total (M : Matrix) := M.a + M.b + M.c + M.d

def identity : Matrix := ⟨1, 0, 0, 1⟩

/-- Left multiplication by the sign-normalized conjugate of A^e S. -/
def step (s : Syllable) (M : Matrix) : Matrix :=
  let t := s.excess
  let x := t * (M.a + M.c)
  let y := t * (M.b + M.d)
  if s.pos then ⟨M.a + 2*M.c + x, M.b + 2*M.d + y, M.c + x, M.d + y⟩
  else ⟨M.a + x, M.b + y, M.c + 2*M.a + x, M.d + 2*M.b + y⟩

def product : Word → Matrix
  | [] => identity
  | s :: w => step s (product w)

def positives : Word → Nat
  | [] => 0
  | s :: w => (if s.pos then 1 else 0) + positives w

def negatives : Word → Nat
  | [] => 0
  | s :: w => (if s.pos then 0 else 1) + negatives w

def excessSum : Word → Nat
  | [] => 0
  | s :: w => s.excess + excessSum w

theorem count_length (w : Word) : positives w + negatives w = w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => cases h : s.pos <;> simp [positives, negatives, h] <;> omega

private structure Bounds (w : Word) : Prop where
  a : 1 ≤ (product w).a
  d : 1 ≤ (product w).d
  b : 2 * positives w + excessSum w ≤ (product w).b
  c : 2 * negatives w + excessSum w ≤ (product w).c
  trace : 2 + 4 * positives w * negatives w + 2 * w.length * excessSum w ≤
    (product w).trace

private theorem bounds (w : Word) : Bounds w := by
  induction w with
  | nil => constructor <;> decide
  | cons s w ih =>
    have ha := ih.a
    have hd := ih.d
    have hb := ih.b
    have hc := ih.c
    have ht := ih.trace
    have hlen := count_length w
    have hx := Nat.mul_le_mul_left s.excess (show 1 ≤ (product w).a + (product w).c by omega)
    have hy := Nat.mul_le_mul_left s.excess (show 1 ≤ (product w).b + (product w).d by omega)
    have htotal : 2 + 2*w.length ≤ (product w).a + (product w).c + ((product w).b + (product w).d) := by omega
    have hscale := Nat.mul_le_mul_left s.excess htotal
    simp only [Nat.mul_one] at hx hy
    simp only [Nat.mul_add] at hscale
    cases h : s.pos <;> constructor <;>
      simp [product, step, positives, negatives, excessSum, h, Matrix.trace,
        Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at * <;>
      first | omega | grind


/-- The nonnegative constant and linear contributions to the trace. -/
theorem trace_lower (w : Word) :
    2 + 4 * positives w * negatives w + 2 * w.length * excessSum w ≤ (product w).trace :=
  (bounds w).trace

/-- Abelianization of an alternating word starting with an A-power. -/
def sums : Word → Int × Int
  | [] => (0, 0)
  | s :: w => ((sums w).2 + s.exponent, (sums w).1)

private theorem equal_of_uniform (s : Syllable) (w : Word)
    (h : ∀ x ∈ w, x = s) (hp : w.length % 2 = 0) : (sums w).1 = (sums w).2 := by
  match w with
  | [] => rfl
  | [x] => simp at hp
  | x :: y :: t =>
    have ex := h x (by simp)
    have ey := h y (by simp)
    have ih := equal_of_uniform s t (fun z hz => h z (by simp [hz])) (by simp at hp; omega)
    simp [sums, ex, ey, ih]

private theorem zero_excess {w : Word} (h : excessSum w = 0) {x : Syllable}
    (hx : x ∈ w) : x.excess = 0 := by
  induction w with
  | nil => simp at hx
  | cons s t ih =>
    simp [excessSum] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

private theorem uniform_pos {w : Word} (h : negatives w = 0) {x : Syllable}
    (hx : x ∈ w) : x.pos = true := by
  induction w with
  | nil => simp at hx
  | cons s t ih =>
    cases hs : s.pos <;> simp [negatives, hs] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs
    · exact ih h hx

private theorem uniform_neg {w : Word} (h : positives w = 0) {x : Syllable}
    (hx : x ∈ w) : x.pos = false := by
  induction w with
  | nil => simp at hx
  | cons s t ih =>
    cases hs : s.pos <;> simp [positives, hs] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs
    · exact ih h hx

/-- A cyclically alternating word of trace at most 14 with unequal sums
has at most six syllables. -/
theorem length_le_six {w : Word} (hp : w.length % 2 = 0)
    (hneq : (sums w).1 ≠ (sums w).2) (ht : (product w).trace ≤ 14) :
    w.length ≤ 6 := by
  apply Classical.byContradiction
  intro hl
  have h := trace_lower w
  have hlen := count_length w
  have hz : excessSum w = 0 := by
    by_cases e : excessSum w = 0
    · exact e
    · have := Nat.mul_le_mul_left (2*w.length) (show 1 ≤ excessSum w by omega)
      omega
  have hmix : positives w = 0 ∨ negatives w = 0 := by
    by_cases p : positives w = 0
    · exact Or.inl p
    by_cases n : negatives w = 0
    · exact Or.inr n
    have pp := Nat.mul_le_mul_left (positives w) (show 1 ≤ negatives w by omega)
    have nn := Nat.mul_le_mul_right (negatives w) (show 1 ≤ positives w by omega)
    simp only [Nat.mul_one, Nat.one_mul] at pp nn
    rw [Nat.mul_assoc 4] at h
    omega
  apply hneq
  rcases hmix with p | n
  · apply equal_of_uniform ⟨false,0⟩ w _ hp
    intro x hx
    have he := zero_excess hz hx
    have hs := uniform_neg p hx
    cases x; simp_all
  · apply equal_of_uniform ⟨true,0⟩ w _ hp
    intro x hx
    have he := zero_excess hz hx
    have hs := uniform_pos n hx
    cases x; simp_all


def positivePower (e : Nat) : Syllable := ⟨true, e⟩

/-- Canonical representatives, in manuscript order. The argument of
`positivePower` is the excess, so 0 denotes exponent 1. -/
def fiveWords : List Word :=
  let a := positivePower 0
  let a₂ := positivePower 1
  [[a₂,a], [positivePower 2,a], [a₂,a,a,a],
   [positivePower 3,a], [a₂,a,a,a,a,a]]

/-- Even cyclic rotation preserves the distinction between A and B. -/
def IsListed (w : Word) : Prop :=
  ∃ v ∈ fiveWords, ∃ j : Nat, w = v.rotateLeft (2*j)

private def spellings (n budget : Nat) : List Word :=
  match n with
  | 0 => [[]]
  | n+1 => (List.range (budget+1)).flatMap fun d =>
      (spellings n (budget-d)).flatMap fun w => [⟨true,d⟩ :: w, ⟨false,d⟩ :: w]

private theorem mem_spellings (w : Word) {b : Nat} (h : excessSum w ≤ b) :
    w ∈ spellings w.length b := by
  induction w generalizing b with
  | nil => simp [spellings]
  | cons s t ih =>
    simp only [excessSum] at h
    have hb : s.excess < b+1 := by omega
    have ht := ih (b := b-s.excess) (by omega)
    simp only [List.length_cons, spellings, List.mem_flatMap, List.mem_range]
    refine ⟨s.excess, hb, t, ht, ?_⟩
    cases s with | mk pos d => cases pos <;> simp

private def listedRotations : List Word :=
  fiveWords.flatMap fun v => [v, v.rotateLeft 2, v.rotateLeft 4]

private theorem listed_of_mem {w : Word} (h : w ∈ listedRotations) : IsListed w := by
  obtain ⟨v, hv, hh⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with h | h | h
  · exact ⟨v,hv,0,by simpa using h⟩
  · exact ⟨v,hv,1,h⟩
  · exact ⟨v,hv,2,h⟩

private def passes (w : Word) : Bool :=
  decide ((product w).trace ≤ 14 ∧ (sums w).1 > (sums w).2 ∧ 0 < (sums w).2)

private def trials := spellings 2 3 ++ spellings 4 1 ++ spellings 6 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem finite_check :
    trials.all (fun w => !passes w || listedRotations.contains w) = true := by decide

/-- Classification up to cyclic rotation of the alternating powers. -/
theorem classified {w : Word} (hp : w.length % 2 = 0) (horder : (sums w).1 > (sums w).2)
    (hpos : 0 < (sums w).2) (ht : (product w).trace ≤ 14) : IsListed w := by
  have hl := length_le_six hp (by omega) ht
  have hz : w.length ≠ 0 := by
    intro hh
    have hw : w = [] := List.length_eq_zero_iff.mp hh
    subst w
    simp [sums] at hpos
  have htr := trace_lower w
  have hm : w ∈ trials := by
    have casesL : w.length = 2 ∨ w.length = 4 ∨ w.length = 6 := by omega
    rcases casesL with h | h | h
    · rw [h] at htr
      have := mem_spellings w (b := 3) (by omega)
      simp [trials, h] at *
      grind
    · rw [h] at htr
      have := mem_spellings w (b := 1) (by omega)
      simp [trials, h] at *
      grind
    · rw [h] at htr
      have := mem_spellings w (b := 1) (by omega)
      simp [trials, h] at *
      grind
  have hh := List.all_eq_true.mp finite_check w hm
  have good : passes w = true := by simp [passes, ht, horder, hpos]
  apply listed_of_mem
  simpa [good] using hh


/-- Integer lift for the standard generators and their powers. -/
structure ZMatrix where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def ZMatrix.mul (X Y : ZMatrix) : ZMatrix :=
  ⟨X.a*Y.a+X.b*Y.c, X.a*Y.b+X.b*Y.d, X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩

def ZMatrix.neg (X : ZMatrix) : ZMatrix := ⟨-X.a, -X.b, -X.c, -X.d⟩

def ZMatrix.trace (X : ZMatrix) : Int := X.a + X.d

def Matrix.integral (X : Matrix) : ZMatrix := ⟨X.a, X.b, X.c, X.d⟩

def ZMatrix.one : ZMatrix := ⟨1,0,0,1⟩

def powA (n : Int) : ZMatrix := ⟨1,2*n,0,1⟩
def powB (n : Int) : ZMatrix := ⟨1,0,-2*n,1⟩

/-- Evaluate the alternating powers starting from generator A (true) or B (false). -/
def evaluate : Bool → Word → ZMatrix
  | _, [] => ZMatrix.one
  | g, s :: t => (if g then powA s.exponent else powB s.exponent).mul (evaluate (!g) t)

private theorem mul_assoc (X Y Z : ZMatrix) : (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  cases X; cases Y; cases Z
  simp [ZMatrix.mul] <;> grind

private theorem mul_neg (X Y : ZMatrix) : X.mul Y.neg = (X.mul Y).neg := by
  simp [ZMatrix.mul, ZMatrix.neg] <;> grind

private theorem neg_mul (X Y : ZMatrix) : X.neg.mul Y = (X.mul Y).neg := by
  simp [ZMatrix.mul, ZMatrix.neg] <;> grind

private theorem neg_neg (X : ZMatrix) : X.neg.neg = X := by simp [ZMatrix.neg]

private def basis : ZMatrix := ⟨1,1,1,-1⟩

/-- Change of basis, allowing the two possible signs of an SL₂ lift. -/
private def Compatible (X Y : ZMatrix) : Prop :=
  X.mul basis = basis.mul Y ∨ X.mul basis = (basis.mul Y).neg

private theorem compatible_mul {X Y Z T : ZMatrix} (h : Compatible X Y)
    (k : Compatible Z T) : Compatible (X.mul Z) (Y.mul T) := by
  unfold Compatible at *
  rw [mul_assoc, ←mul_assoc basis]
  rcases k with k | k <;> rw [k] <;>
    simp only [mul_neg, ←mul_assoc X] <;>
    rcases h with h | h <;> rw [h] <;> simp [neg_mul, neg_neg]

private def shear (s : Syllable) : ZMatrix :=
  let e : Int := s.excess
  if s.pos then ⟨1+e, 2+e, e, 1+e⟩ else ⟨1+e, e, 2+e, 1+e⟩

private theorem integral_step (s : Syllable) (X : Matrix) :
    (step s X).integral = (shear s).mul X.integral := by
  cases h : s.pos <;>
    simp [step, Matrix.integral, shear, ZMatrix.mul, h, Int.natCast_add, Int.natCast_mul]
      <;> grind

private theorem compatible_pair (s t : Syllable) :
    Compatible ((powA s.exponent).mul (powB t.exponent)) ((shear s).mul (shear t)) := by
  unfold Compatible
  cases hs : s.pos <;> cases ht : t.pos <;>
    simp [basis, shear, powA, powB, Syllable.exponent, ZMatrix.mul, ZMatrix.neg, hs, ht] <;>
    first | left; grind | right; grind

private theorem compatible_word (w : Word) (h : w.length % 2 = 0) :
    Compatible (evaluate true w) (product w).integral := by
  match w with
  | [] => left; rfl
  | [s] => simp at h
  | s :: t :: tail =>
    have ih := compatible_word tail (by simp at h; omega)
    have step₂ := compatible_mul (compatible_pair s t) ih
    simpa [evaluate, product, integral_step, mul_assoc] using step₂

/-- The nonnegative trace used in the classification equals the absolute
trace of the actual integer matrix of the alternating powers. -/
theorem absTrace_eq (w : Word) (h : w.length % 2 = 0) :
    (evaluate true w).trace.natAbs = (product w).trace := by
  have hc := compatible_word w h
  generalize evaluate true w = X at hc ⊢
  generalize product w = M at hc ⊢
  cases X with | mk a b c d =>
    cases M with | mk aa bb cc dd =>
      unfold Compatible at hc
      simp [basis, Matrix.integral, ZMatrix.mul, ZMatrix.neg] at hc
      simp only [ZMatrix.trace, Matrix.trace]
      rcases hc with hh | hh
      · have e : a + d = ((aa+dd : Nat) : Int) := by omega
        rw [e]
        first | rfl | rw [Int.natAbs_neg]; rfl
      · have e : a + d = -((aa+dd : Nat) : Int) := by omega
        rw [e]
        first | rfl | rw [Int.natAbs_neg]; rfl

theorem classified_of_absTrace {w : Word} (hp : w.length % 2 = 0)
    (horder : (sums w).1 > (sums w).2) (hpos : 0 < (sums w).2)
    (ht : (evaluate true w).trace.natAbs ≤ 14) : IsListed w := by
  exact classified hp horder hpos (by rwa [←absTrace_eq w hp])

end Goldberg.Words
