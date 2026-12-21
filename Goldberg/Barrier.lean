import Std
namespace Goldberg.Barrier
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def b : Rat := 481264/1000000
def poles : List (Rat × Rat) :=
  [(7/2,81947/1000000),(4,-832127/1000000),(10,-1774270/1000000)]
def terms : List (Rat × Rat) :=
  (2,4*b) :: poles.flatMap fun (p,c) =>
    [(p-2,c*(p-2)),(p+2,-c*(p+2)),(2-2/p,2*c*(2-2/p)/p^2),
      (2+2/p,2*c*(2+2/p)/p^2)]
def lin (v : List Rat) (a b : Rat) : List Rat :=
  List.zipWith (fun x y => a*x+b*y) (v++[0]) (0::v)
def numerator (a b' c d : Rat) : List Rat :=
  (terms.foldl (fun (p,t) (h,m) =>
    let f := fun v => lin v (a+h^2*c) (b'+h^2*d)
    (List.zipWith (fun x y => x-m*y) (f p) (lin t c d),f t))
    ([1-2*b],[1])).1
def checkPoly (p : List Rat) : Prop := p.length = 14 ∧ p.all (fun x => decide (0 < x)) = true
theorem pieces : checkPoly (numerator 0 4 1 1) ∧ checkPoly (numerator 4 1 1 0) := by
  unfold checkPoly
  decide +kernel
def s : Rat := 1414213562/1000000000
def val : Rat := s * (poles.foldl (fun x (p,c) => x+4*c/(p^2-2)) (2*b))
def cutoff : Rat := 253/10000
theorem threshold : 0 < s ∧ s^2 < 2 ∧ 0 < val ∧ val < 1 ∧
    (31416/40000)*(1-val) < cutoff-cutoff^3/3 := by decide +kernel
#print axioms pieces
#print axioms threshold
end Goldberg.Barrier
