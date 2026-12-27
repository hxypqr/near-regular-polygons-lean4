import Polygon.OrbitSquareDimensionParity

/-! # Seven generators for the fixed ring of the square representation -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad

variable {V : Type}

def seven (s b z u v : V → ℝ) : Fin 7 → V → ℝ :=
  ![s,u^2+v^2,b^2,b*(u^2-v^2),(u^2-v^2)^2,z^2,z*u*v]

lemma first_ordering (s b z u v : V → ℝ) :
    Algebra.adjoin ℝ ({u^2,z^2,u*z,v,b,s} : Set (V → ℝ)) =
    Algebra.adjoin ℝ ({v,u*z,u^2,z^2,b,s} : Set (V → ℝ)) := by
  congr 1
  ext w
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

lemma second_ordering (s b z u v : V → ℝ) :
    Algebra.adjoin ℝ ({v^2,(u*z)^2,v*(u*z),u^2,z^2,b,s} : Set (V → ℝ)) ≤
    Algebra.adjoin ℝ ({b,u^2-v^2,u^2+v^2,z^2,z*u*v,s} : Set (V → ℝ)) := by
  let S : Set (V → ℝ) := {b,u^2-v^2,u^2+v^2,z^2,z*u*v,s}
  let R := Algebra.adjoin ℝ S
  have hw : u^2+v^2 ∈ R := Algebra.subset_adjoin (by simp [S])
  have hd : u^2-v^2 ∈ R := Algebra.subset_adjoin (by simp [S])
  have hu : u^2 ∈ R := by
    convert R.smul_mem (R.add_mem hw hd) (1/2:ℝ) using 1
    funext x
    simp
    ring
  have hv : v^2 ∈ R := by convert R.sub_mem hw hu using 1; ring
  have hz : z^2 ∈ R := Algebra.subset_adjoin (by simp [S])
  apply Algebra.adjoin_le
  rintro a (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact hv
  · rw [mul_pow]; exact R.mul_mem hu hz
  · rw [show v*(u*z) = z*u*v by ring]
    exact Algebra.subset_adjoin (by simp)
  · exact hu
  · exact hz
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)

lemma seven_range (s b z u v : V → ℝ) :
    Set.range (seven s b z u v) =
      ({b^2,(u^2-v^2)^2,b*(u^2-v^2),u^2+v^2,z^2,z*u*v,s} : Set (V → ℝ)) := by
  ext a
  simp only [seven,Matrix.range_cons,Matrix.range_empty,Set.singleton_union,
    Set.union_empty,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem invariant_generated (s b z u v : V → ℝ) (U W E : V → V)
    (hu : ∀ x, u (U x) = -u x) (hz : ∀ x, z (U x) = -z x)
    (hv : fixed U v) (hb : fixed U b) (hs : fixed U s)
    (hv' : ∀ x, v (W x) = -v x) (hz' : ∀ x, z (W x) = -z x)
    (hu' : fixed W u) (hb' : fixed W b) (hs' : fixed W s)
    (hb'' : ∀ x, b (E x) = -b x) (hu'' : ∀ x, u (E x) = v x)
    (hv'' : ∀ x, v (E x) = u x) (hz'' : fixed E z) (hs'' : fixed E s)
    {f : V → ℝ} (hf : f ∈ Algebra.adjoin ℝ ({u,z,v,b,s} : Set (V → ℝ)))
    (hU : fixed U f) (hW : fixed W f) (hE : fixed E f) :
    f ∈ Algebra.adjoin ℝ (Set.range (seven s b z u v)) := by
  have h₁ := eliminate U u z {v,b,s} hu hz (by rintro a (rfl|rfl|rfl) <;> assumption) hf hU
  rw [first_ordering] at h₁
  have h₂ := eliminate W v (u*z) {u^2,z^2,b,s} hv' (by
    intro x
    simp [hu' x,hz']) (by
      rintro a (rfl|rfl|rfl|rfl)
      · intro x; simp [hu' x]
      · intro x; simp [hz']
      · exact hb'
      · exact hs') h₁ hW
  rw [seven_range]
  apply eliminate E b (u^2-v^2) {u^2+v^2,z^2,z*u*v,s} hb'' _
    _ (second_ordering s b z u v h₂) hE
  · intro x; simp [hu'',hv'']
  · rintro a (rfl|rfl|rfl|rfl)
    · intro x; simp [hu'',hv'',add_comm]
    · intro x; simp [hz'' x]
    · intro x; simp [hz'' x,hu'',hv'']; ring
    · exact hs''

end OrbitFactor.Quad
end Polygon
