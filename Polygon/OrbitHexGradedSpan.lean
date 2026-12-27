import Polygon.OrbitHexGradedModes

/-! Every real linear functional on the marked slice has an expansion
in the nine explicit complex coordinates. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark OrbitFactor Dihedral DihedralGroup Module Finset
open scoped ComplexConjugate

def basisSpan : Submodule ℂ (V → ℂ) := Submodule.span ℂ (Set.range (fun i => ⇑(Y i)))

lemma Y_mem (j : Var) : ⇑(Y j) ∈ basisSpan := Submodule.subset_span (Set.mem_range_self j)

lemma mode_mem (w : Z) : ⇑(mode w) ∈ basisSpan := by
  by_cases h : w = 1
  · rw [h,mode_one]
    exact basisSpan.zero_mem
  have hex : ∀ k : Z, k ≠ 1 → ∃ j : Var, positive j = true ∧ wt j = k := by decide
  obtain ⟨j,hj,rfl⟩ := hex w h
  simpa only [Y,hj,if_true] using Y_mem j

lemma rotate_mem (a : Z) : (fun x => coord 0 (ρ (r a) x)) ∈ basisSpan := by
  have he : (fun x => coord 0 (ρ (r a) x)) =
      ∑ w : Z, ZMod.stdAddChar (w*a) • ⇑(mode w) := by
    funext x
    rw [← mode_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun w _ => mode_cyclic w a x
  rw [he]
  exact basisSpan.sum_mem fun w _ => basisSpan.smul_mem _ (mode_mem w)

lemma coord_mem (i : Fin 6) : ⇑(coord i) ∈ basisSpan := by
  obtain ⟨a,ha⟩ := ((ZMod.finEquiv 6).symm.toEquiv.trans (Equiv.neg _)).surjective i
  change -posIdx a = i at ha
  have h := basisSpan.smul_mem (ZMod.stdAddChar (-a)) (rotate_mem a)
  have he : ZMod.stdAddChar (-a) • (fun x => coord 0 (ρ (r a) x)) = ⇑(coord i) := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,coord_rot,ha,← mul_assoc,← AddChar.map_add_eq_mul,
      neg_add_cancel,AddChar.map_zero_eq_one,one_mul]
  rwa [he] at h

lemma reflected_mem {f : V → ℂ} (hf : f ∈ basisSpan) :
    (fun x => f (ρ (sr 0) x)) ∈ basisSpan := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j,rfl⟩ := hf
    have h := Y_mem (σ j)
    rw [reflection] at h
    exact h
  | zero => exact basisSpan.zero_mem
  | add f g _ _ hf hg => exact basisSpan.add_mem hf hg
  | smul c f _ hf => exact basisSpan.smul_mem c hf

lemma conj_coord_mem (i : Fin 6) : (fun x => conj (coord i x)) ∈ basisSpan := by
  simp_rw [← coord_ref]
  exact reflected_mem (coord_mem (-i))

lemma inner_plane (p q : Plane) : (inner ℝ p q : ℂ) =
    (conj (plus p)/2)*plus q + (plus p/2)*conj (plus q) := by
  apply Complex.ext <;> simp [PiLp.inner_apply,Fin.sum_univ_two,plus] <;> ring

lemma inner_mem (y : V) : (fun x : V => (inner ℝ y x : ℂ)) ∈ basisSpan := by
  have he : (fun x : V => (inner ℝ y x : ℂ)) =
      ∑ i, ((conj (coord i y)/2) • ⇑(coord i) +
        (coord i y/2) • (fun x => conj (coord i x))) := by
    funext x
    change (inner ℝ y.val x.val : ℂ) = _
    rw [PiLp.inner_apply]
    simp only [Complex.ofReal_sum,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,coord_apply,inner_plane]
  rw [he]
  exact basisSpan.sum_mem fun i _ => basisSpan.add_mem (basisSpan.smul_mem _ (coord_mem i))
    (basisSpan.smul_mem _ (conj_coord_mem i))

private lemma riesz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ : Dual ℝ E) : ∃ y : E, ∀ x, ξ x = inner ℝ y x := by
  obtain ⟨y,hy⟩ := (InnerProductSpace.toDual ℝ E).surjective ξ.toContinuousLinearMap
  refine ⟨y,fun x => ?_⟩
  change ξ.toContinuousLinearMap x = _
  rw [← hy,InnerProductSpace.toDual_apply_apply]

theorem expansion (ξ : Dual ℝ V) : ∃ c : Var → ℂ,
    ∀ x : V, (ξ x : ℂ) = ∑ i, c i * Y i x := by
  obtain ⟨y,hy⟩ := riesz (E:=V) ξ
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (v:=fun i => ⇑(Y i)) ℂ).mp (inner_mem y)
  refine ⟨c,fun x => ?_⟩
  rw [hy]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun hc x).symm

end Polygon.Hexagon.Graded

