import Polygon.CapacityStrictGradient

/-! Realize every compact smooth test as a vector of the energy
space. This is a linear injection preserving both quadratic forms. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set MeasureTheory

def functions (K : Body) : Submodule ℝ (Plane → ℝ) where
  carrier := {u | Trials.Smooth u ∧ tsupport u ⊆ interior K.pts}
  zero_mem' := ⟨⟨contDiff_const,by simp [HasCompactSupport,tsupport]⟩,by simp [tsupport]⟩
  add_mem' := by
    rintro u v ⟨hu,hs⟩ ⟨hv,ht⟩
    exact ⟨⟨hu.cd.add hv.cd,hu.cp.add hv.cp⟩,(tsupport_add u v).trans (union_subset hs ht)⟩
  smul_mem' := by
    rintro r u ⟨hu,hs⟩
    exact ⟨hu.scale r,(tsupport_smul_subset_right (fun _ => r) u).trans hs⟩

variable {K : Body}
lemma smooth_mem (u : functions K) : Trials.Smooth u.val := u.property.1

lemma trial_pair (u : functions K) : Strict.pair (smooth_mem u) ∈ Strict.H0 K :=
  (Strict.tests K).le_topologicalClosure ⟨u.val,smooth_mem u,u.property.2,rfl⟩

def trial (K : Body) : functions K →ₗ[ℝ] space K where
  toFun u := ⟨(Strict.pair (smooth_mem u)).2,_,trial_pair u⟩
  map_add' u v := Subtype.ext (congrArg Prod.snd
    (Strict.pair_add (smooth_mem u) (smooth_mem v) (smooth_mem (u+v))))
  map_smul' r u := Subtype.ext (congrArg Prod.snd (Strict.pair_smul (smooth_mem u) r))

lemma trial_energy (u : functions K) : ‖trial K u‖^2 = Trials.energy u.val :=
  Strict.pair_energy (smooth_mem u)

lemma trial_mass (u : functions K) : ‖inclusion K (trial K u)‖^2 = Trials.mass u.val := by
  rw [inclusion_eq (trial K u) (trial_pair u)]
  exact Strict.pair_mass (smooth_mem u)

lemma trial_ne {u : functions K} (hu : u ≠ 0) : trial K u ≠ 0 := by
  have hn : u.val ≠ 0 := fun h => hu (Subtype.ext h)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  have hm : 0 < Trials.mass u.val := integral_pos_of_integrable_nonneg_nonzero
    ((smooth_mem u).cd.continuous.pow 2) (smooth_mem u).mass_int (fun _ => sq_nonneg _)
    (x := p) (pow_ne_zero _ hp)
  intro h
  rw [← trial_mass u,h,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hm
  exact lt_irrefl _ hm

lemma trial_dense (w : space K) :
    ∃ u : ℕ → functions K, Filter.Tendsto (fun i => trial K (u i)) Filter.atTop (nhds w) := by
  have hm : (inclusion K w,w.val) ∈ closure (Strict.tests K : Set Strict.Pair) := pair_mem w
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hm
  have he (i) : ∃ u : functions K, trial K u = (⟨(z i).2,(z i).1,
      (Strict.tests K).le_topologicalClosure (hz i)⟩ : space K) := by
    obtain ⟨u,hu,hs,hh⟩ := hz i
    exact ⟨⟨u,hu,hs⟩,Subtype.ext (congrArg Prod.snd hh)⟩
  choose u hu using he
  refine ⟨u,?_⟩
  rw [tendsto_subtype_rng]
  simp_rw [hu]
  exact (continuous_snd.tendsto _).comp ht

end Polygon.Capacity.Dirichlet
