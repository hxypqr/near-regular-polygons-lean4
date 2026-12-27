import Polygon.OrbitLow

/-! # Three geometric rows and the triangular rank test

The triangle criterion is a finite-dimensional geometric assertion.
No heat-row expansion, change of coordinates, or spectral spanning
assertion occurs in its hypotheses. -/
noncomputable section
namespace Polygon
namespace OrbitFactor.Low
open Real Set Filter Topology Module OrbitMark CornerRate Erosion

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {ι Ξ : Type} [Fintype ι] [MeasurableSpace Ξ] {L : Law Ξ} {a C : ℝ}

theorem geom_mem (D : Directions ↥(space n) ι n) (A : Invariants n ι)
    (hD : Computes A D) (S : MarkedSeries hn hR) (hf : S.FullExpansion)
    (B : Motion L) (ha : 0 < a) (ha' : 0.30 < a^2)
    (T : ∀ i, Straight L hn hR (D.dir i) a C) :
    let H := Submodule.span ℝ (S.fullRow A '' Ioi 0)
    areaRow D hn hR ∈ H ∧ lengthRow D hn hR ∈ H ∧ angleRow D T ∈ H := by
  let H := Submodule.span ℝ (S.fullRow A '' Ioi 0)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), ((LinearMap.id : Row ι →ₗ[ℝ] Row ι) ∘ S.fullRow A) t ∈ H := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Submodule.subset_span ⟨t,ht,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := (expansion D A hD S hf B ha ha' T LinearMap.id).mem (by norm_num) h
  exact ⟨h₁,(H.smul_mem_iff (div_ne_zero (neg_ne_zero.mpr (by positivity : √π ≠ 0)) (by norm_num : (2:ℝ) ≠ 0))).mp h₂,(H.smul_mem_iff (by positivity : 4*π ≠ 0)).mp h₃⟩

private theorem three_basis {V : Type} [AddCommGroup V] [Module ℝ V] (x y z : V)
    (hr : finrank ℝ V = 3) (hs : Submodule.span ℝ ({x,y,z} : Set V) = ⊤) :
    ∃ b : Basis (Fin 3) ℝ V, b 0 = x ∧ b 1 = y ∧ b 2 = z := by
  have hs' : ⊤ ≤ Submodule.span ℝ (Set.range ![x,y,z]) := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, hs, le_refl]
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hs' ((Fintype.card_fin 3).trans hr.symm)
  exact ⟨Basis.mk hi hs', Basis.mk_apply hi hs' 0, Basis.mk_apply hi hs' 1, Basis.mk_apply hi hs' 2⟩

def TriangleInput (L : Law Ξ) (hn : 3 ≤ n) (hR : Regular n R)
    (A : Invariants n ι) (a C : ℝ) : Prop :=
  finrank ℝ (Row ι) = 3 ∧ ∃ (D : Directions ↥(space n) ι n),
    Computes A D ∧ ∃ T : ∀ i, Straight L hn hR (D.dir i) a C,
    Submodule.span ℝ ({lengthRow D hn hR,areaRow D hn hR,angleRow D T} : Set (Row ι)) = ⊤

theorem TriangleInput.generation {A : Invariants n ι} (H : TriangleInput L hn hR A a C)
    (ht : n = 3) (S : MarkedSeries hn hR) (hf : S.FullExpansion)
    (B : Motion L) (ha : 0 < a) (ha' : 0.30 < a^2) : Generation (S.fullRow A) n := by
  obtain ⟨hr,D,hD,T,hT⟩ := H
  obtain ⟨b,b₀,b₁,b₂⟩ := three_basis _ _ _ hr hT
  obtain ⟨c,c₀,c₁,c₂⟩ := three_basis _ _ _ (by simp [Triangle.Jet])
    (Triangle.triangle_jet_span zero_lt_one zero_lt_one)
  let e := b.equiv c (Equiv.refl _)
  have h := expansion D A hD S hf B ha ha' T e.toLinearMap
  have he (i : Fin 3) : e.toLinearMap (b i) = c i := Basis.equiv_apply b i c _
  rw [← b₀, ← b₁, ← b₂, he 0, he 1, he 2, c₀, c₁, c₂] at h
  exact (congrArg (Generation (S.fullRow A)) ht).mpr
    (.triangle e.symm 1 1 0.30 zero_lt_one zero_lt_one (by norm_num) h)

end OrbitFactor.Low
end Polygon
