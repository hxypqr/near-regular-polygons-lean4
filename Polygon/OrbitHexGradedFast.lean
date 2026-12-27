import Polygon.OrbitHexPhysicalJet
import Polygon.OrbitHexTables

/-! Finite-field evaluation on the moving real coordinate axes. The
translation blocks are run twice and extrapolated to all parameters. -/
namespace Polygon.Hexagon.Graded.Fast
open Physical Concrete OrbitMark

abbrev K := ZMod 10009
abbrev P := K × K
abbrev Jet := P × P

def q : Label → P :=
  ![(1,0),(5005,6243*5005),(-5005,6243*5005),(-1,0),(-5005,-6243*5005),(5005,-6243*5005)]

def scale (a : K) (p : P) : P := (a*p.1,a*p.2)
def bothScale (a : K) (p : Jet) : Jet := (scale a p.1,scale a p.2)
def dot (p r : P) : K := p.1*r.1+p.2*r.2

def step (y : Label → P) (i : Label) (s : Jet) : Jet :=
  let u := q (i+1)-q i
  let w := y (i+1)-y i
  let d := s.1-q i
  let z := s.2-y i
  let a := 2*dot u d
  let v := 2*(dot u z+dot w d) - a*(dot u w + dot w u)
  (q i + scale a u - d, y i + (scale a w + scale v u) - z)

def run (y : Label → P) : Word → Jet → Jet
  | [] => id
  | i :: w => fun s => step y i (run y w s)

def interp (s t u : Jet) (n : ℕ) :=
  s + bothScale n (t-s) + bothScale (n*((n:K)-1)*5005) (u-t-(t-s))

def jump (y : Label → P) (w : Word) (n : ℕ) (s : Jet) :=
  let t := run y w s
  interp s t (run y w t) n

def start (y : Label → P) (i : Label) : Jet := (q i,y i)
def endval (y : Label → P) (i : Label) (s : Jet) : K := dot (s.1-q i) (s.2-y i)

def short₀ (y : Label → P) : K :=
  endval y 0 (jump y [0,2,4,0,2,4] (4*17) (start y 1)) * (rootsMod 0 : K)⁻¹

def short₁ (y : Label → P) : K :=
  endval y 1 (jump y [1,3,5,1,3,5] (4*24) (start y 2)) * (rootsMod 1 : K)⁻¹

def long (y : Label → P) (j : Fin 12) (o : Bool) : K :=
  let b := trials j
  let a := if o then
    endval y 0 (jump y [0,1,2,3,4,5] (4*b) (jump y [1,4] (12*b) (start y 2)))
    else
    endval y 2 (jump y [1,0,5,4,3,2] (4*b) (jump y [0,3] (12*b) (start y 0)))
  a * (6243 * (rootsMod (index j) : K))⁻¹

def eval (y : Label → P) (j : Fin 12) (o : Bool) : K :=
  short₀ y + short₁ y + long y j o

def disp (w : ZMod 6) (imag : Bool) (i : Label) : P :=
  let z := q (posIdx ((1-w) * ZMod.finEquiv 6 i))
  if imag then (-z.2,z.1) else z

def read (j : Fin 12) (o : Bool) (w : ZMod 6) (positive : Bool) : K :=
  if w = 0 then eval (disp 0 false) j o else
    (eval (disp w false) j o + (if positive then -3303 else 3303) *
      eval (disp w true) j o)*5005

end Polygon.Hexagon.Graded.Fast

