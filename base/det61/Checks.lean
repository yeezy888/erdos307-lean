import Erdos307
/-! Exact verifier. The packed data only propose witnesses for these tests. -/
namespace E307.Det

set_option exponentiation.threshold 4096
def B0 : ℕ := 10^18
def limit : ℕ := 10^41
def scale : ℕ := 10^151
def lengthBound (C : ℕ) := 11*C*C/scale+1
def maxFactor (C : ℕ) := lengthBound C/limit
def maxError (C X : ℕ) := maxFactor C + 2*C*lengthBound C/X + 1

def radius (h x : ℕ) := min (x%h) (h-x%h)
def err (x y : ℕ) := (x-y)+(y-x)
def quad (C U : ℕ) := U*U-4*C*C

def poly (M f e T u v r : ℕ) : Bool :=
  let H := M*M
  let s := radius H (2*r*f*e + M*(u*e+v*f))*T +
    radius H (r*(2*f+e*e)+M*(u+v*e))*T^2 +
    radius H (2*r*e+M*v)*T^3 + radius H r*T^4
  Nat.blt s (radius H (r*f*f+M*u*f))

def box (C U X T : ℕ) : Bool :=
  let D := quad C U
  Nat.blt 0 C && Nat.ble C (10^114) && Nat.ble (4*C*C) (U*U) &&
  Nat.ble D (4*C*(4*C)) && Nat.blt 0 X && Nat.ble (X*X) D &&
  Nat.blt D ((X+1)*(X+1)) && Nat.blt (D+4*C*limit) ((X+T)*(X+T))

def lattice (C U X T u v r : ℕ) : Bool :=
  poly (4*C) (X*X+4*C*(4*C)-quad C U) (2*X) T u v r

def allN (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | i+1 => p (i+1) && allN p i

def filterFactor (C G x : ℕ) : Bool :=
  Nat.ble x 0 || Nat.blt G x || Nat.blt 0 (C%x)

def checkPeriod (C G w d : ℕ) : Bool :=
  allN (fun i => filterFactor C G (i*w+d)) (G/w)

def checkResidue (C G w v i : ℕ) : Bool :=
  let d := i*v%w
  checkPeriod C G w d && checkPeriod C G w ((w-d)%w)

def row (C V G E w v : ℕ) : Bool :=
  let M := 2*C
  let b := (V*w+C)/M
  let R := err (w*V) (b*M)
  let J := (G*R+E*w)/M
  Nat.blt 1 w && Nat.beq ((b*v)%w) 1 && allN (checkResidue C G w v) J

def test (C U X T u v r w₁ v₁ w₂ v₂ : ℕ) : Bool :=
  let G := maxFactor C
  let E := maxError C X
  box C U X T && lattice C U X T u v r &&
  row C (U+X) G E w₁ v₁ && row C (U-X) G E w₂ v₂

def packet (C U e : ℕ) := test C U (e%2^384)
  (e/2^384%2^160) (e/2^544%2^384) (e/2^928%2^384) (e/2^1312%2^192)
  (e/2^1504%2^136) (e/2^1640%2^136) (e/2^1776%2^136) (e/2^1912%2^136)

end E307.Det

