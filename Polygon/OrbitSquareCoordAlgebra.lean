import Polygon.OrbitSquareCoordPhysical

/-! Exact change of the seven square coordinates under the inverse affine matrix. -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical

def D (x : Slice) := l x ^ 2 + b x ^ 2 - (1/4:ℝ)*z x ^ 2
def E (x : Slice) := 2 * (z x * u x * v x - l x * w x)

lemma gramW_eq (x : Slice) :
    gramU x ^ 2 + gramV x ^ 2 =
      ((l x ^ 2 + b x ^ 2 + (1/4:ℝ)*z x ^ 2) * w x -
        2*l x * (b x * d x + z x*u x*v x)) / (det x ^ 2) := by
  unfold gramU gramV w d
  rw [div_pow,div_pow,← add_div]
  congr 1
  ring

lemma gramD_eq (x : Slice) :
    gramU x ^ 2 - gramV x ^ 2 = (D x * d x + b x*E x) / (det x ^ 2) := by
  unfold gramU gramV D E w d
  rw [div_pow,div_pow,← sub_div]
  congr 1
  ring

lemma gramBD_eq (x : Slice) :
    gramB x * (gramU x ^ 2 - gramV x ^ 2) =
      l x * (D x * (b x*d x) + b x ^ 2 * E x) / (det x ^ 2) := by
  rw [gramB_eq,gramD_eq,← mul_div_assoc]
  congr 1
  ring

lemma gramDD_eq (x : Slice) :
    (gramU x ^ 2 - gramV x ^ 2)^2 =
      (D x ^ 2 * d x ^ 2 + 2*D x * (b x*d x) * E x + b x ^ 2 * E x ^ 2)
        / ((det x ^ 2)^2) := by
  rw [gramD_eq,div_pow]
  congr 1
  ring

lemma gramZUV_eq (x : Slice) :
    gramZ x * gramU x * gramV x =
      l x * ((l x ^ 2 - b x ^ 2 + (1/4:ℝ)*z x ^ 2)*(z x*u x*v x) +
        (1/2:ℝ)*z x ^ 2*(b x*d x-l x*w x)) / (det x ^ 2) := by
  rw [gramZ_eq,mul_assoc (l x * z x)]
  unfold gramU gramV d w
  rw [div_mul_div_comm,← mul_div_assoc,← pow_two]
  congr 1
  ring

end OrbitFactor.Quad.Physical
end Polygon
