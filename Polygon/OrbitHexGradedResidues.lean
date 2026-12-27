import Polygon.OrbitHexGradedTable
import Polygon.OrbitHexTables

/-! The two 12-by-9 lists of proposed covector residues.  The checks
below compute every entry of all six blocks from these lists. -/
namespace Polygon.Hexagon.Graded
open Concrete

abbrev F := ZMod 10009

def primary : Fin 12 → Var → F :=
  ![![9164,4620,7962,5493,3502,9889,4495,3816,1729],
    ![3753,7133,9176,6632,381,9889,4495,1810,8623],
    ![5428,8634,4807,438,2595,9889,4495,3558,5438],
    ![7024,146,1300,3078,740,9889,4495,2030,4882],
    ![2730,2885,8251,6598,6174,9889,4495,4642,9737],
    ![8093,2192,5407,2467,7992,9889,4495,6167,8849],
    ![8270,3760,923,9405,6044,9889,4495,7750,574],
    ![9906,4032,4639,8015,5843,9889,4495,7166,9256],
    ![2908,2057,4593,8910,9939,9889,4495,5531,7872],
    ![9987,7450,9827,6694,9724,9889,4495,3560,9585],
    ![748,3874,9840,6297,7425,9889,4495,3152,2542],
    ![3272,7877,5210,3142,2491,9889,4495,1445,29]]

def secondary : Fin 12 → Var → F :=
  ![![9164,4620,7962,3792,7559,9889,4495,7462,8092],
    ![3753,7133,9176,8402,8375,9889,4495,4347,6086],
    ![5428,8634,4807,7739,5282,9889,4495,1162,7834],
    ![7024,146,1300,2856,8966,9889,4495,606,6306],
    ![2730,2885,8251,849,3869,9889,4495,5461,8918],
    ![8093,2192,5407,7140,6885,9889,4495,4573,434],
    ![8270,3760,923,5255,3191,9889,4495,6307,2017],
    ![9906,4032,4639,5600,4436,9889,4495,4980,1433],
    ![2908,2057,4593,7981,10007,9889,4495,3596,9807],
    ![9987,7450,9827,3719,3639,9889,4495,5309,7836],
    ![748,3874,9840,5723,8135,9889,4495,8275,7428],
    ![3272,7877,5210,9262,2140,9889,4495,5762,5721]]

def residue (j : Fin 12) (o : Bool) := if o then primary j else secondary j

def productMod (c : Var → F) (l : W) : F := (l.map c).prod

def factorMod (t : Term) (k : ℕ) : F :=
  if t.column = k then t.factor else 0

def realMod (c : Var → F) (l : W) : F :=
  (productMod c l + productMod (c ∘ σ) l) * 5005

def componentMod (i : Fin 6) (k : Fin (width i)) (c : Var → F) : F :=
  ((items i).map fun t => t.count * (realMod c t.letters * factorMod t k.val)).sum

def entryMod (i : Fin 6) (j k : Fin (width i)) : F :=
  table₁ (sample i j) * componentMod i k (primary (sample i j)) +
  table₂ (sample i j) * componentMod i k (secondary (sample i j))

end Polygon.Hexagon.Graded

