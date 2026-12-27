import Polygon.OrbitSquareMapComplete

/-! # The generalized eigenproblem on the reference square

For each small marking the transported moving modes solve the
variational equation against every energy test. Conversely, a
nontrivial solution gives one of the min-max eigenvalues.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Tail.Physical
open scoped RealInnerProductSpace
variable {R K : Body} {x : Slice} {P : H K ≃L[ℝ] H R}

def Generalized (x : Slice) (μ : ℝ) (u : H R) : Prop :=
  ∀ v : H R, pulledEnergy x u v = μ * pulledMass x u v

lemma Pull.weak (h : Pull x P) (i : ℕ) :
    Generalized x (eigen K i) (P (Tail.Physical.b K i)) := by
  intro v
  obtain ⟨w,rfl⟩ := P.surjective v
  rw [(h _ _).1,(h _ _).2]
  exact Tail.Physical.weak K i w

lemma Pull.orthogonal (h : Pull x P) (i j : ℕ) :
    pulledEnergy x (P (Tail.Physical.b K i)) (P (Tail.Physical.b K j)) =
      if i = j then 1 else 0 := by
  rw [(h _ _).1,orthonormal_iff_ite.mp (Tail.Physical.b K).orthonormal]

lemma Pull.off (h : Pull x P) {μ : ℝ} {u : H R} (hu : Generalized x μ u)
    {i : ℕ} (hi : eigen K i ≠ μ) :
    ⟪Tail.Physical.b K i,P.symm u⟫ = 0 := by
  obtain ⟨v,rfl⟩ := P.surjective u
  rw [P.symm_apply_apply]
  have he := hu (P (Tail.Physical.b K i))
  rw [(h _ _).1,(h _ _).2,real_inner_comm,real_inner_comm (embed K (Tail.Physical.b K i)),
    Tail.Physical.weak] at he
  have hz := (mul_eq_zero.mp ((sub_mul ..).trans (sub_eq_zero.mpr he))).resolve_left
    (sub_ne_zero.mpr hi)
  rw [Tail.Physical.weak,hz,mul_zero]

private lemma coord_ne {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ℕ ℝ X) (u : X) (hu : ∀ j, ⟪b j,u⟫ = 0) : u = 0 := by
  apply b.repr.injective
  ext j
  simp [HilbertBasis.repr_apply_apply,hu]

private lemma transport_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid X] [AddCommMonoid Y] [Module ℝ X] [Module ℝ Y] (T : X ≃L[ℝ] Y) (u : X) :
    T u = 0 ↔ u = 0 := by simp

set_option maxHeartbeats 600000 in
lemma Pull.spectrum (h : Pull x P) (μ : ℝ) :
    (∃ u : H R, u ≠ 0 ∧ Generalized x μ u) ↔ ∃ i : ℕ, eigen K i = μ := by
  constructor
  · rintro ⟨u,hne,hu⟩
    by_contra! ho
    apply hne
    apply (transport_zero P.symm u).mp
    exact coord_ne (Tail.Physical.b K) _ (fun j => h.off hu (ho j))
  · rintro ⟨i,rfl⟩
    refine ⟨P (Tail.Physical.b K i),?_,h.weak i⟩
    exact mt (transport_zero P (Tail.Physical.b K i)).mp
      ((Tail.Physical.b K).orthonormal.ne_zero i)

def massMode (P : H K ≃L[ℝ] H R) (i : ℕ) : H R :=
  P (Real.sqrt (eigen K i) • Tail.Physical.b K i)

lemma Pull.gram (h : Pull x P) (i j : ℕ) :
    pulledMass x (massMode P i) (massMode P j) = if i = j then 1 else 0 := by
  unfold massMode
  rw [(h _ _).2,map_smul,map_smul]
  exact orthonormal_iff_ite.mp (on_mass K) i j

private lemma scale_inner {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u w : X) (r : ℝ) : ⟪r • u,w⟫ = r * ⟪u,w⟫ := real_inner_smul_left _ _ _

private lemma scale_norm {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ℕ ℝ X) (i : ℕ) (r : ℝ) :
    ‖Real.sqrt r • b i‖ = Real.sqrt r := by
  rw [norm_smul,b.orthonormal.norm_eq_one,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_one]

lemma Pull.mass_weak (h : Pull x P) (i : ℕ) :
    Generalized x (eigen K i) (massMode P i) := by
  intro v
  obtain ⟨w,rfl⟩ := P.surjective v
  unfold massMode
  rw [(h _ _).1,(h _ _).2,map_smul,scale_inner (Tail.Physical.b K i) w,real_inner_smul_left,
    Tail.Physical.weak,mul_left_comm]

theorem normalized_spectrum (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), ∃ w : ℕ → H R,
      (∀ i j, pulledMass x (w i) (w j) = if i = j then 1 else 0) ∧
      (∀ i, Generalized x (eigen (body hn hR x) i) (w i)) ∧
      ∀ i, ‖w i‖ ≤ 2 * Real.sqrt (eigen (body hn hR x) i) := by
  filter_upwards [full_pull hn hR,comparison hn hR] with x hx hb
  obtain ⟨P,hw,hp⟩ := hx
  refine ⟨massMode P,hp.gram,hp.mass_weak,?_⟩
  intro i
  let K := body hn hR x
  have h := (hb _ (hw (Real.sqrt (eigen K i) • Tail.Physical.b K i))).1
  have he := scale_norm (Tail.Physical.b K) i (eigen K i)
  change ‖massMode P i‖ ≤ 2 * ‖Real.sqrt (eigen K i) • Tail.Physical.b K i‖ at h
  rwa [he] at h

theorem generalized_spectrum (hn : 3 ≤ 4) (hR : Regular 4 R) :
    ∀ᶠ x in 𝓝 (0:Slice), ∃ P : H (body hn hR x) ≃L[ℝ] H R, Pull x P ∧
      (∀ i : ℕ, Generalized x (eigen (body hn hR x) i)
        (P (Tail.Physical.b (body hn hR x) i))) ∧
      ∀ μ : ℝ, (∃ u : H R, u ≠ 0 ∧ Generalized x μ u) ↔
        ∃ i : ℕ, eigen (body hn hR x) i = μ := by
  filter_upwards [full_pull hn hR] with x hx
  obtain ⟨P,_,hp⟩ := hx
  exact ⟨P,hp,hp.weak,hp.spectrum⟩

end OrbitFactor.Quad.Physical
end Polygon
