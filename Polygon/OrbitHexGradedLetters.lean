import Polygon.OrbitHexGradedBase

namespace Polygon.Hexagon.Graded

def wt : Var → Z := ![0,1,-1,2,-2,2,-2,3,3]
def σ : Var → Var := ![0,2,1,4,3,6,5,8,7]

def positive : Var → Bool := ![true,false,true,true,false,false,true,true,false]

lemma involutive (j : Var) : σ (σ j) = j := by fin_cases j <;> decide
lemma weight_flip (j : Var) : wt (σ j) = -wt j := by fin_cases j <;> decide

lemma positive_flip {j : Var} (hj : j ≠ 0) : positive (σ j) = !positive j := by
  revert hj
  fin_cases j <;> decide

def weight (l : W) : Z := (l.map wt).sum
def twist (l : W) := l.map σ

end Polygon.Hexagon.Graded

