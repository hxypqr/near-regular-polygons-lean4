import Polygon.OrbitBandApproach

/-! # Keeping the full multiplicities of surviving words -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Filter Topology Module Wave OrbitMark OrbitMark.Closing
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w : Fin k → ℝ} {T U : Finset (Fin m)}
    {z : Fin m} {p : Fin m → ℝ} {u : ℝ}

def active (w : Fin k → ℝ) := Finset.univ.filter fun i => w i ≠ 0

def surviving (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ) (z : Fin m) (U : Finset (Fin m))
    (i : Fin k) := w i ≠ 0 ∧ (D i).sense z U = false

omit [NeZero n] in
lemma reindex {w : Fin k → ℝ} (e : Fin (Fintype.card ↥(active w)) ≃ ↥(active w))
    (f : Fin k → ℝ) (hf : ∀ i, w i = 0 → f i = 0) :
    ∑ j, f (e j).val = ∑ i, f i := by
  rw [Equiv.sum_comp e (fun i => f i.val)]
  change ∑ i ∈ (active w).attach, f i.val = _
  rw [Finset.sum_attach]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact hf _ (by simpa [active] using hi)

theorem band_residues {target : space n → ℝ}
    (hp : SmoothAngles p)
    (hocc : ∃ i, surviving D w z U i)
    (hplace : ∀ i, surviving D w z U i → ∃ P : Placement n, ∀ g, P.Align g →
      ∀ x, (D i).covector F p x = target (action n g⁻¹ x))
    (hw : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
      BandProof hn hR d (moment (approachWeight D w U z u t s)
        (fun i => (D i).covector F (sweep n p T z t s)) d)) :
    Nonempty (BandResidues hn hR d u target) := by
  let e := (Fintype.equivFin ↥(active w)).symm
  let I := Finset.univ.filter fun j => (D (e j).val).sense z U = false
  let ξ := fun t s j => (D (e j).val).covector F (sweep n p T z t s)
  refine ⟨⟨_,I,?_,ξ,?_,?_,?_,?_⟩⟩
  · obtain ⟨i,hi,hz⟩ := hocc
    obtain ⟨j,hj⟩ := e.surjective ⟨i,by simp [active,hi]⟩
    exact ⟨j,by simp [I,hj,hz]⟩
  · filter_upwards [hp.shifted n z] with t ht j x
    exact (D (e j).val).slide_covector F ht T x
  · intro j x
    simp only [ξ,sweep,slide_zero]
    exact (D (e j).val).continuous_covector F hp z x
  · intro j hj
    simp only [ξ,sweep,slide_zero,shift_zero]
    exact hplace _ ⟨(Finset.mem_filter.mp (e j).property).2,(Finset.mem_filter.mp hj).2⟩
  · filter_upwards [hw] with t ht
    filter_upwards [ht] with s h
    convert h using 1
    funext x
    unfold moment
    let f := fun i => approachWeight D w U z u t s i *
      ((D i).covector F (sweep n p T z t s) x)^d
    have hz' : ∀ i, w i = 0 → f i = 0 := by
      intro i hi
      simp only [f,approachWeight,if_pos hi,zero_mul]
    rw [← reindex e f hz']
    apply Finset.sum_congr rfl
    intro j _
    have hj : w (e j).val ≠ 0 := (Finset.mem_filter.mp (e j).property).2
    cases h' : (D (e j).val).sense z U <;>
      simp [f,approachWeight,hj,h',I,ξ,offset,triple,Pole.approaching]

end Polygon.Transfer.Shear.Order

