import Polygon.OrbitArmInsert
import Polygon.OrbitArmPairs

/-! # Collecting all moving powers and the fixed tail of a period -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

variable {f : ℕ → List (Fin n)} {r : ℝ}

theorem Varies.period (hn : 5 ≤ n) (V : Varies n e f p r) (hp : Path.Translation p) :
    ∃ U : Word ↥(space n), Outer n e U r ∧ U.wind (0,0) = Path.atom p ∧
      ∀ a : ℕ, 0 < a → ∀ b : ℕ, ∀ x : space n,
        Develops x (U.wind (a,b)) (fun t : ℝ => Path.iso (t • x) (f a)) := by
  obtain ⟨W,hw,h₀,h₁⟩ := V
  refine ⟨.join W (.fixed (Path.atom p)),by simpa using Outer.join hw (Outer.fixed (Path.atom p)),
    by rw [Word.wind,Word.wind,h₀,one_mul],?_⟩
  intro a ha b x
  have hh := (h₁ a ha b x).mul (Path.develops (by omega : 3 ≤ n) hp x)
  rw [Word.wind,Word.wind]
  convert hh using 1
  funext t
  simp

lemma pairs_translation (hn : 5 ≤ n) (i k : Fin n) :
    Path.Translation (blocks (pairList i k) n) := by
  intro p
  rw [paired,Core.full hn,Core.full hn,zero_add]

lemma pairs_vector (hn : 5 ≤ n) (i k : Fin n) :
    (Path.atom (blocks (pairList i k) n)).v = (n:ℝ) • (Core.normal i - Core.normal k) := by
  change develop _ 0 = _
  rw [paired,Core.full hn,zero_add]

theorem copies_develop {A : Segment ↥(space n)} {x : space n}
    (H : Develops x A (fun t : ℝ => Path.iso (t • x) p)) (m : ℕ) :
    Develops x (A ^ m) (fun t : ℝ => Path.iso (t • x) (copies p m)) := by
  have hh := H.zpow (m:ℤ)
  rw [zpow_natCast,zpow_natCast] at hh
  convert hh using 1
  funext t
  rw [copies_iso,Pi.pow_apply]

end Polygon.Transfer.Shear.Core.Arms
