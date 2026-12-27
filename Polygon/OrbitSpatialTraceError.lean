import Polygon.OrbitHexWaveSommerfeldMergeTrace

/-! # Arbitrarily small trace errors under bounded left and right factors -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Transfer NormalForm.Cone
variable {σ : ℝ}

abbrev OperatorFamily := Body → ℝ → Operators Ambient

def UniformBound (F : OperatorFamily) :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ K h, ‖F K h‖ ≤ L

def TraceError (σ : ℝ) (F G : OperatorFamily) :=
  ∀ q : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, σ ≤ spectralSlope K →
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient)
      (A B : Operators Ambient),
      ‖spatialTrace b (A * F K h * B) - spatialTrace b (A * G K h * B)‖ ≤
        M * ‖A‖ * ‖B‖ * h^q

variable {F G H : OperatorFamily}

theorem UniformBound.mul (hf : UniformBound F) (hg : UniformBound G) :
    UniformBound (F * G) := by
  obtain ⟨L,hL,hf⟩ := hf
  obtain ⟨M,hM,hg⟩ := hg
  exact ⟨L*M,mul_nonneg hL hM,fun K h => (norm_mul_le _ _).trans
    (mul_le_mul (hf K h) (hg K h) (norm_nonneg _) hL)⟩

theorem uniform_fixed (X : Operators Ambient) : UniformBound (fun _ _ => X) :=
  ⟨‖X‖,norm_nonneg _,fun _ _ => le_rfl⟩

theorem TraceError.refl (σ : ℝ) (F : OperatorFamily) : TraceError σ F F := by
  intro q
  refine ⟨0,le_rfl,?_⟩
  intro K _ h _ _ ι b A B
  simp

theorem TraceError.trans (h : TraceError σ F G) (k : TraceError σ G H) : TraceError σ F H := by
  intro q
  obtain ⟨L,hL,hl⟩ := h q
  obtain ⟨M,hM,hm⟩ := k q
  refine ⟨L+M,add_nonneg hL hM,?_⟩
  intro K hs u hu hv ι b A B
  simp only [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hl K hs u hu hv b A B) (hm K hs u hu hv b A B))

theorem TraceError.right (h : TraceError σ F G) (k : UniformBound H) :
    TraceError σ (F * H) (G * H) := by
  intro q
  obtain ⟨L,hL,hl⟩ := h q
  obtain ⟨M,hM,hm⟩ := k
  refine ⟨L*M,mul_nonneg hL hM,?_⟩
  intro K hs u hu hv ι b A B
  have he := hl K hs u hu hv b A (H K u * B)
  simp only [Pi.mul_apply,mul_assoc] at he ⊢
  refine he.trans ?_
  have hb := (norm_mul_le (H K u) B).trans
    (mul_le_mul_of_nonneg_right (hm K u) (norm_nonneg _))
  calc
    _ ≤ L*(‖A‖*((M*‖B‖)*u^q)) := by gcongr
    _ = _ := by ring

theorem TraceError.left (h : TraceError σ F G) (k : UniformBound H) :
    TraceError σ (H * F) (H * G) := by
  intro q
  obtain ⟨L,hL,hl⟩ := h q
  obtain ⟨M,hM,hm⟩ := k
  refine ⟨L*M,mul_nonneg hL hM,?_⟩
  intro K hs u hu hv ι b A B
  simp only [Pi.mul_apply,← mul_assoc]
  refine (hl K hs u hu hv b (A * H K u) B).trans ?_
  have ha := (norm_mul_le A (H K u)).trans
    (mul_le_mul_of_nonneg_left (hm K u) (norm_nonneg _))
  calc
    _ ≤ L*(‖A‖*M)*‖B‖*u^q := by gcongr
    _ = _ := by ring

end Polygon.Hexagon.Packet.Spectral.Window
