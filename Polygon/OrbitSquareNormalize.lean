import Polygon.OrbitSquareQuadratic

/-! # Normalizing the projected rows of the discriminants -/
noncomputable section
namespace Polygon.OrbitFactor.Quad
open Square
open Filter Topology

def diagVec (B L : ℝ) : Square.Row :=
  B^2 • unit 2 + (2*B*L) • unit 3 + L^2 • unit 4

def crossVec (D T : ℝ) : Square.Row :=
  D^2 • unit 5 + (2*D*T) • unit 6 + T^2 • ((-(1:ℝ)/4) • unit 4)

theorem even_normalize {B : ℝ} (hB : B ≠ 0) (L : ℝ) :
    evenRow (L/B) = (B^2)⁻¹ • diagVec B L := by
  ext i
  fin_cases i <;> simp +decide [evenRow,diagVec,unit] <;> field_simp

theorem odd_normalize {D : ℝ} (hD : D ≠ 0) (T B L : ℝ) :
    ∃ w, oddRow (T/D) w = (D^2)⁻¹ • (diagVec B L + crossVec D T) := by
  refine ⟨![B^2 / D^2, 2*B*L / D^2, (L^2-T^2/4)/D^2], ?_⟩
  ext i
  fin_cases i <;> simp +decide [oddRow,diagVec,crossVec,unit] <;>
    field_simp
  ring

variable {ι : Type} [Fintype ι] {A : Invariants 4 ι}
variable {e : Square.Row ≃ₗ[ℝ] OrbitFactor.Row ι} {s b z u v : Slice → ℝ}
variable {f g a t H : Slice → ℝ} {B L D T : ℝ}
    {p q p' q' : OrbitFactor.Row ι}

lemma Coordinates.even_split (h : Coordinates A e s b z u v)
    (hB : B ≠ 0) (hf : HasRow A f B p) (hg : HasRow A g L q)
    (ha : HasRow A a 0 p')
    (hH : ∀ᶠ x in 𝓝 (0:Slice),
      H x = (b x * f x + (u x ^ 2 - v x ^ 2) * g x)^2 + a x ^ 2) :
    e (evenRow (L/B)) = (B^2)⁻¹ • A.projection.project (Wave.jet 4 H) := by
  have he := (((h.diagonal hf hg).add ha.sq).congr (g:=H) hH).projected
  simp only [zero_smul,add_zero] at he
  rw [even_normalize hB, map_smul, he]
  rfl

lemma Coordinates.odd_split (h : Coordinates A e s b z u v)
    (hD : D ≠ 0) (hf : HasRow A f B p) (hg : HasRow A g L q)
    (ha : HasRow A a D p') (ht : HasRow A t T q')
    (hH : ∀ᶠ x in 𝓝 (0:Slice),
      H x = (b x * f x + (u x ^ 2 - v x ^ 2) * g x)^2 + (z x * a x + u x * v x * t x)^2) :
    ∃ w, e (oddRow (T/D) w) = (D^2)⁻¹ • A.projection.project (Wave.jet 4 H) := by
  have he := (((h.diagonal hf hg).add (h.cross ha ht)).congr (g:=H) hH).projected
  obtain ⟨w,hw⟩ := odd_normalize hD T B L
  refine ⟨w, ?_⟩
  rw [hw, map_smul, map_add, he]
  rfl

end Polygon.OrbitFactor.Quad
