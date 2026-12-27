import Polygon.OrbitHexWaveSpatial
import Polygon.CapacitySqueeze

/-! The complex Dirichlet modes span the full subspace of L² functions
zero off the interior. In particular the compressed spatial cutoffs act
by honest pointwise multiplication. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Tail MeasureTheory Filter Submodule Capacity.Dirichlet
open scoped InnerProductSpace

variable {K : Body} {z : Ambient}

lemma mode_outside (K : Body) (i : ℕ) :
    ∀ᵐ p ∂volume, p ∉ interior K.pts → mode K i p = 0 := by
  let u := Tail.Physical.b K i
  have hz : ∀ᵐ p ∂volume, p ∉ interior K.pts → Tail.Physical.embed K u p = 0 :=
    Polygon.Strict.vanish (pair_mem u.val)
  filter_upwards [mode_ae K i,hz,Lp.coeFn_smul (Real.sqrt (eigen K i))
    (Tail.Physical.embed K u)] with p hp hh he h
  rw [hp]
  change ((Real.sqrt (eigen K i) • Tail.Physical.embed K u) p : ℂ) = 0
  rw [he,Pi.smul_apply,hh h,smul_zero,Complex.ofReal_zero]

lemma outside (hz : z ∈ closed K) : ∀ᵐ p ∂volume, p ∉ interior K.pts → z p = 0 := by
  change z ∈ closure (span ℂ (Set.range (mode K)) : Set Ambient) at hz
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have he : ∀ᵐ p ∂volume, ∀ n : ℕ, p ∉ interior K.pts → v n p = 0 := by
    apply ae_all_iff.mpr
    intro n
    have hw : ∀ y ∈ span ℂ (Set.range (mode K)),
        ∀ᵐ p ∂volume, p ∉ interior K.pts → y p = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        exact mode_outside K i
      | zero =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with p hp _
        exact hp
      | add v w _ _ hv hw =>
        filter_upwards [hv,hw,Lp.coeFn_add v w] with p hp hq hr h
        rw [hr,Pi.add_apply,hp h,hq h,zero_add]
      | smul c v _ hv =>
        filter_upwards [hv,Lp.coeFn_smul c v] with p hp hq h
        rw [hq,Pi.smul_apply,hp h,smul_zero]
    exact hw _ (hv n)
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [he,hφ] with p hp hφp hp'
  exact tendsto_nhds_unique hφp
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hp (φ i) hp').symm))

def complexify : Tail.Physical.M →L[ℝ] Ambient := Complex.ofRealCLM.compLpL 2 volume

lemma lifted_mem (K : Body) (v : Tail.Physical.H K) :
    complexify (Tail.Physical.embed K v) ∈ closed K := by
  let L := complexify.comp (Tail.Physical.embed K)
  have ht := ((Tail.Physical.b K).hasSum_repr v).mapL L
  refine (span ℂ (Set.range (mode K))).isClosed_topologicalClosure.mem_of_tendsto
    ht (Eventually.of_forall fun s => ?_)
  apply (closed K).sum_mem
  intro i _
  rw [map_smul]
  apply (closed K).smul_of_tower_mem
  change complexify (Tail.Physical.embed K (Tail.Physical.b K i)) ∈ closed K
  rw [Tail.Physical.singular,map_smul]
  exact (closed K).smul_of_tower_mem _ (mem K i)

lemma orthogonal_ae (hz : z ∈ (closed K)ᗮ) :
    ∀ᵐ p ∂volume, p ∈ interior K.pts → z p = 0 := by
  refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp z).locallyIntegrable (by norm_num)).locallyIntegrableOn _) ?_
  intro g hcd hcp hs
  let u : functions K := ⟨g,⟨hcd,hcp⟩,hs⟩
  let v : Tail.Physical.H K := ⟨trial K u,pair_mem (trial K u)⟩
  have he := hz _ (lifted_mem K v)
  rw [L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
    (Tail.Physical.embed K v),trial_ae u] with p hp hq
  change g p • z p = ⟪complexify (Tail.Physical.embed K v) p,z p⟫_ℂ
  have hh : complexify (Tail.Physical.embed K v) p = (g p:ℂ) :=
    hp.trans (congrArg Complex.ofRealCLM hq)
  rw [hh,RCLike.inner_apply,Complex.conj_ofReal,Complex.real_smul,mul_comm]

theorem mass_iff : z ∈ closed K ↔ ∀ᵐ p ∂volume, p ∉ interior K.pts → z p = 0 := by
  refine ⟨outside,fun hz => ?_⟩
  rw [← Submodule.orthogonal_orthogonal (closed K)]
  intro y hy
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [orthogonal_ae hy,hz] with p hp hq
  by_cases hh : p ∈ interior K.pts
  · simp [hp hh]
  · simp [hq hh]

theorem FilterMask.op_ae (m : FilterMask) (v : Mass K) :
    ∀ᵐ p ∂volume, includeMass K (m.op K v) p = m.f p * includeMass K v p := by
  have hv : m.clip v.val ∈ closed K := by
    apply mass_iff.mpr
    filter_upwards [outside v.property,m.clip_ae v.val] with p hp hq h
    rw [hq,hp h,mul_zero]
  let w : Mass K := ⟨m.clip v.val,hv⟩
  have he : m.op K v = w := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
  rw [he]
  exact m.clip_ae _

end Polygon.Hexagon.Packet.Spectral
