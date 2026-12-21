import Std

/- Rational arithmetic for the six intervals in the derivative estimate. -/
namespace Goldberg
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

def r : Rat := 51/2000
def R : Rat := 13/500
def U : Rat := 7/10
def k : Rat := 1/25
def q : Rat := 1+68*r
def h : Rat := 1-r^2
def T : Rat := 52/5
theorem finalChecks :
    8*k < 1 ∧ r-4*k*r^2 > 253/10000 ∧
    2*(2+q+1/q)/h^3+8*r^4/h^4 < T ∧ h > 2*k*T*r ∧
    r*(34+8*k*T)+8*r^4/h < 953/1000 ∧
    R*34 < 1 ∧ R*19 < 1/2 ∧ R*33 < 3/2 ∧ R*36 < 1 := by decide +kernel

def coeff (x y : Rat) (D : Nat) : List Rat :=
  let a := x^2/2
  let b := x^3/6
  let c := x^4/24
  let d := x^5/120
  let e := x^6/720
  [1, y*x, y^2*(x+a), y^3*(x+2*a+b), y^4*(x+3*a+3*b+c),
    y^5*(x+4*a+6*b+4*c+d), y^6*(x+5*a+10*b+10*c+5*d+e)].take (D+1)

def loss (x y t : Rat) (n D : Nat) (pos : Bool) : Rat :=
  let as := (coeff ((n : Rat)*x) t D).zipIdx
  let bs := (coeff ((n : Rat)*y) (r/t) D).zipIdx
  as.foldl (fun s a => s + a.1 * bs.foldl (fun w b =>
    let j := if pos then (n+a.2)-b.2 else a.2-(n+b.2)
    w + b.1 * (if j == 0 then 1 else 1-(j : Rat)*(R/t)^(j-1))) 0) 0

def side (t C P S E scale : Rat) (N D : Nat) (pos : Bool) (a b : Rat) : Rat :=
  let z := scale*E/U
  let tail := C*z^(N+1)/(((N+1 : Nat) : Rat)*t*(1-z))
  (List.range N).foldl (fun s j =>
    let n : Nat := j+1
    let A := if n == 1 then a else if n == 2 then b else C/((n : Rat)*U^n)
    s + A*scale^n*(E^n-loss P S t n D pos)/t) tail

def ok (second : Bool) (p s e u v m a b c d goal : Rat) : Prop :=
  let t : Rat := if second then 17/100 else 14/100
  let C : Rat := if second then 59 else 66
  let N := if second then 5 else 3
  let D := if second then 6 else 4
  let evalSide := side t C (p/10000) (s/10000) (e/10000)
  u*e < 70000000 ∧ v*e < 70000000 ∧ m*p/10000/(1-R)^2 +
    evalSide (u/10000) N D true a b + evalSide (v/10000) N D false c d < goal


def partialExp (x : Rat) : Rat :=
  (List.range 12).foldr (fun j s => 1+x*s/((j+1 : Nat) : Rat)) 1
def inputs (second : Bool) (l f p s e u v : Rat) : Prop :=
  let t : Rat := if second then 17/100 else 14/100
  let L : Rat := if second then 1929/1000 else 636/1000
  let H : Rat := if second then 193/100 else 637/1000
  let y := (p*t/(1-t)+s*r/(t-r))/10000
  0 ≤ l ∧ l < f ∧ f ≤ 100 ∧ 2*R < t ∧ r < R ∧ t < 1 ∧ 0 < L ∧ L ≤ H ∧ H < 2 ∧
  0 < p ∧ 0 < s ∧ 0 < e ∧ 0 < u ∧ 0 < v ∧
  2*H*(f+r*(100-f))/(1-r^2) ≤ p/100 ∧
  2*H*(100-l+r*l)/(1-r^2) ≤ s/100 ∧
  0 ≤ y ∧ y ≤ 2 ∧ partialExp y + 2*y^13/6227020800 ≤ e/10000 ∧
  t ≤ u/10000*partialExp (l*L/100) ∧ r/t ≤ v/10000*partialExp ((100-f)*L/100)

#print axioms finalChecks
theorem row1 : inputs true 0 8 3997 38626 21458 1700 255 ∧
    ok true 3997 38626 21458 1700 255 2 15 19 15 19 34 := by
  unfold inputs ok
  decide +kernel
#print axioms row1

theorem row2 : inputs true 8 32 13030 35614 24483 1457 405 ∧
    ok true 13030 35614 24483 1457 405 2 15 19 15 19 34 := by
  unfold inputs ok
  decide +kernel
#print axioms row2

theorem row3 : inputs true 32 75 29216 26581 29081 917 927 ∧
    ok true 29216 26581 29081 917 927 2 15 19 15 19 34 := by
  unfold inputs ok
  decide +kernel
#print axioms row3

theorem row4 : inputs true 75 100 38626 10395 26501 401 1500 ∧
    ok true 38626 10395 26501 401 1500 2 15 19 15 19 34 := by
  unfold inputs ok
  decide +kernel
#print axioms row4

theorem row5 : inputs false 0 42 5543 12749 14538 1400 1260 ∧
    ok false 5543 12749 14538 1400 1260 3 7 29 21 34 19 ∧
    ok false 5543 12749 14538 1400 1260 1 10 28 6 20 19 ∧
    ok false 5543 12749 14538 1400 1260 3 21 34 7 29 33 ∧
    ok false 5543 12749 14538 1400 1260 2 26 26 4 13 36 := by
  unfold inputs ok
  decide +kernel
#print axioms row5

theorem row6 : inputs false 42 100 12749 7531 14554 1072 1822 ∧
    ok false 12749 7531 14554 1072 1822 3 7 29 21 34 19 ∧
    ok false 12749 7531 14554 1072 1822 1 10 28 6 20 19 ∧
    ok false 12749 7531 14554 1072 1822 3 21 34 7 29 33 ∧
    ok false 12749 7531 14554 1072 1822 2 26 26 4 13 36 := by
  unfold inputs ok
  decide +kernel
#print axioms row6

/-- The very same first row fails if one replaces 34 by 33. -/
theorem goal33Fails : ¬ ok true 3997 38626 21458 1700 255 2 15 19 15 19 33 := by
  unfold ok
  decide +kernel
#print axioms goal33Fails
end Goldberg
