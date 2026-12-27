import Polygon.Scaling
import Polygon.Index

/-! Uniform variational bounds from packings of disjoint open disks.
A single bump is translated to every center. Disjointness makes mass
and energy additive, so the Rayleigh bound is independent of the
number of disks. -/

noncomputable section
namespace Polygon.Trials
open Set Metric MeasureTheory

private lemma uniform_bump {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, ∀ x : Plane, ∃ v : Plane → ℝ, Smooth v ∧ v x = 1 ∧
      tsupport v ⊆ ball x r ∧ energy v ≤ b * mass v := by
  obtain ⟨u,hs,hcp,hcd,_,hu0⟩ :=
    exists_contDiff_tsupport_subset (n:=⊤) (ball_mem_nhds (0 : Plane) hr)
  have hu : Smooth u := ⟨hcd,hcp⟩
  have hm : 0 < mass u :=
    integral_pos_of_integrable_nonneg_nonzero (hu.cd.continuous.pow 2) hu.mass_int
      (fun _ => sq_nonneg _) (x:=0) (by simp [hu0])
  refine ⟨energy u / mass u,?_⟩
  intro x
  let e : Plane ≃ᵢ Plane := IsometryEquiv.addLeft x
  let φ := Scaling.similarity e 0 (by norm_num : (0:ℝ)<1)
  have hφ (y : Plane) : φ y = e y := by simp [φ, Scaling.similarity_apply]
  have h₀ : e 0 = x := by change x + 0 = x; simp
  have h₁ : φ 0 = x := (hφ 0).trans h₀
  refine ⟨u ∘ φ.symm,Scaling.smooth_transport e 0 one_pos hu,?_,?_,?_⟩
  · rw [Function.comp_apply,← h₁,φ.symm_apply_apply,hu0]
  · intro y hy
    have ht := hs (tsupport_comp_subset_preimage u φ.symm.continuous hy)
    rw [mem_ball] at ht ⊢
    rw [← e.dist_eq,← hφ,φ.apply_symm_apply,h₀] at ht
    exact ht
  · apply (Scaling.energy_transport e 0 one_pos hu).trans
    rw [show mass (u ∘ φ.symm) = mass u by
      simpa using Scaling.mass_transport e 0 one_pos u]
    exact (div_mul_cancel₀ _ hm.ne').symm.le

private lemma packed_space {b r : ℝ} (hr : 0 < r) (x : ℕ → Plane)
    (hb : ∀ y : Plane, ∃ v : Plane → ℝ, Smooth v ∧ v y = 1 ∧
      tsupport v ⊆ ball y r ∧ energy v ≤ b * mass v)
    (n : ℕ) (hd : ∀ i k : ℕ, i < k → k < n → Disjoint (ball (x i) r) (ball (x k) r)) :
    ∃ V : Submodule ℝ (Plane → ℝ), FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n ∧
      ∀ u ∈ V, Smooth u ∧ (∀ y ∈ tsupport u, ∃ i < n, y ∈ ball (x i) r) ∧
        energy u ≤ b * mass u := by
  induction n with
  | zero =>
    refine ⟨⊥,by infer_instance,by simp,?_⟩
    intro u hu
    have hu0 : u = 0 := by simpa using hu
    subst u
    exact ⟨⟨contDiff_const,by simp [HasCompactSupport,tsupport]⟩,
      by simp [tsupport], by simp [energy,mass]⟩
  | succ n ih =>
    obtain ⟨V,hfin,hV,hbV⟩ := ih (fun i k hi hk => hd i k hi (Nat.lt_succ_of_lt hk))
    obtain ⟨v,hv,hvx,hsv,hev⟩ := hb (x n)
    have hv0 : v ≠ 0 := by intro h; simp [h] at hvx
    have hdis (u) (hu : u ∈ V) : Disjoint (tsupport u) (ball (x n) r) := by
      apply Set.disjoint_left.mpr
      intro y hy
      obtain ⟨i,hi,hyi⟩ := (hbV u hu).2.1 y hy
      exact Set.disjoint_left.mp (hd i n hi (Nat.lt_succ_self n)) hyi
    have hi : Disjoint V (ℝ ∙ v) := by
      apply Submodule.disjoint_span_singleton.mpr
      intro h
      have hz := (away (u:=v) (x:=x n) (fun h' =>
        Set.disjoint_left.mp (hdis v h) h' (mem_ball_self hr))).1
      exact False.elim (one_ne_zero (hvx.symm.trans hz))
    refine ⟨V ⊔ ℝ ∙ v,by infer_instance,?_,?_⟩
    · have h := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ v)
      rw [hi.eq_bot,hV,finrank_span_singleton hv0] at h
      simpa using h
    intro f hf
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨hcu,hsu,heu⟩ := hbV u hu
    have hs : tsupport (a • v) ⊆ ball (x n) r :=
      (tsupport_smul_subset_right (fun _ => a) v).trans hsv
    have hcv := hv.scale a
    refine ⟨⟨hcu.cd.add hcv.cd,hcu.cp.add hcv.cp⟩,?_,?_⟩
    · intro y hy
      rcases tsupport_add u (a • v) hy with hy' | hy'
      · obtain ⟨i,hi,hiy⟩ := hsu y hy'
        exact ⟨i,Nat.lt_succ_of_lt hi,hiy⟩
      · exact ⟨n,Nat.lt_succ_self _,hs hy'⟩
    · obtain ⟨hm,he⟩ := add_disjoint hcu hcv ((hdis u hu).mono_right hs)
      rw [he,hm,mul_add,energy_scale a hv,mass_scale,mul_left_comm b (a^2)]
      exact add_le_add heu (mul_le_mul_of_nonneg_left hev (sq_nonneg _))

/-- A body containing j+1 pairwise disjoint open disks of the same
radius has its zero-based j-th eigenvalue bounded in terms of that
radius alone. -/
theorem disk_bound {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, ∀ (K : Body) (j : ℕ) (x : ℕ → Plane),
      (∀ i ≤ j, ball (x i) r ⊆ K.pts) →
      (∀ i k : ℕ, i < k → k ≤ j → Disjoint (ball (x i) r) (ball (x k) r)) →
      eigen K j ≤ b := by
  obtain ⟨b,hb⟩ := uniform_bump hr
  refine ⟨b,?_⟩
  intro K j x hs hd
  obtain ⟨V,hfin,hV,htrial⟩ := packed_space hr x hb (j+1)
    (fun i k hi hk => hd i k hi (Nat.le_of_lt_succ hk))
  apply csInf_le (show BddBelow {c | admissible K j c} from ⟨0,fun _ h => admissible_nonneg h⟩)
  refine ⟨V,hfin,hV,?_⟩
  intro u hu
  obtain ⟨hcu,hsu,heu⟩ := htrial u hu
  refine ⟨hcu.cd,hcu.cp,?_,heu⟩
  intro y hy
  obtain ⟨i,hi,hiy⟩ := hsu y hy
  exact interior_maximal (hs i (Nat.le_of_lt_succ hi)) isOpen_ball hiy

end Polygon.Trials
