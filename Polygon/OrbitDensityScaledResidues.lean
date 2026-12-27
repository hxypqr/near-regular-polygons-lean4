import Polygon.OrbitDensityScaledPair
import Polygon.OrbitDensityScaledTests
import Polygon.OrbitDensityScaledGrid

/-! # The inner residues of arbitrarily rescaled observations

The proof follows OrbitInnerApproach, OrbitInnerResidues and OrbitInnerFamily.
All scalar factors have been removed before taking either residue. -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Filter Topology Module Real Wave OrbitMark OrbitMark.Closing
variable {n m r k l l' d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {o o' : Fin m → ℕ} {z : Fin m} {p : Fin m → ℝ} {u : ℝ}

theorem StringOf.scaled_approach (J : StringOf F D l' U o' E' w') (H : StringOf F D l T o E w)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) (hl : l+2 < r) (hl' : l'+2 < r)
    (dl : n ∣ l) (dl' : n ∣ l') (hd : Disjoint U T)
    (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (hg : ∀ i, (D i).legal F) (hu : Mirror.Generic u)
    (h₁ : Locked n U o' u p) (h₂ : Locked n T o (u+1) p)
    (h₃ : Lift n (units n (p z)) (u+M n+3/2))
    (B : ℕ) (y : Fin m → ℝ) (hy : ∀ i, y i ≠ 0)
    (hw : ∀ x : Fin m → ℝ, (∀ i, ∃ b : ℕ, B ≤ b ∧ x i = (b:ℝ)⁻¹) →
      ∃ G : Fin m → Label n A, (∀ i, (F i).MatchesAt (G i) (x i)) ∧
        ScaledPair hn hR G D (w' * w) (E' ∪ E) d U o' T o) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
      Process hn hR d (moment (approachWeight D (w' * w) U z u t s)
        (fun i => (D i).varied F (sweep n p T z t s) y) d) := by
  have hp := final_regular hu hall h₁ h₂ h₃
  have hzu : z ∉ U := fun h => hz (Finset.mem_union_left _ h)
  have hzt : z ∉ T := fun h => hz (Finset.mem_union_right _ h)
  filter_upwards [last_avoid (F := F) (D := D) h₅ hr hall hp] with t ht
  filter_upwards [ht,next_generic hu] with s hs hv
  have hq := h₁.freeze hd hzu t s
  have hq' := h₂.move hzt t s
  have hz' : Lift n (units n (sweep n p T z t s z)) (u+M n+3/2+t) := by
    simpa [sweep,slide,shift,hzt,units_step] using h₃.add t
  have hmask : approachWeight D (w' * w) U z u t s =
      masked D (fun i => (F i).chord) (w' * w) (E' ∪ E) (sweep n p T z t s) := by
    funext i
    unfold approachWeight
    split
    next h => simp [masked,h]
    next h =>
      exact (J.terminal H h₅ hr hl hl' dl dl' hd hz hall hc i h (hg i)
        _ _ _ _ hq hq' hz').symm
  rw [hmask]
  apply continue_scaled_inner F D _ _ B _ y hy
  intro x hx
  obtain ⟨G,hmatch,hh⟩ := hw x hx
  have he : (fun i => (F i).chord) = (fun i => (G i).chord) :=
    funext fun i => (hmatch i).1
  have ho : Outside G D (E' ∪ E) (sweep n p T z t s) := by
    rw [H.removed,J.removed]
    unfold Outside at hs ⊢
    rwa [← he]
  refine ⟨G,hmatch,?_⟩
  rw [he]
  exact hh _ _ hu hv _ hq hq' ho

end Polygon.Transfer.Shear.Order

namespace Polygon.Transfer.Shear.Order
open Filter Topology Module Wave OrbitMark OrbitMark.Closing
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w : Fin k → ℝ} {T U : Finset (Fin m)}
    {z : Fin m} {p : Fin m → ℝ} {u : ℝ}


theorem scaled_inner_residues {y : Fin m → ℝ} {target : space n → ℝ}
    (hp : SmoothAngles p)
    (hocc : ∃ i, surviving D w z U i)
    (hplace : ∀ i, surviving D w z U i → ∃ P : Placement n, ∀ g, P.Align g →
      ∀ x, (D i).varied F p y x = target (action n g⁻¹ x))
    (hw : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
      Process hn hR d (moment (approachWeight D w U z u t s)
        (fun i => (D i).varied F (sweep n p T z t s) y) d)) :
    Nonempty (ResidueData hn hR d u target) := by
  let e := (Fintype.equivFin ↥(active w)).symm
  let I := Finset.univ.filter fun j => (D (e j).val).sense z U = false
  let ξ := fun t s j => (D (e j).val).varied F (sweep n p T z t s) y
  refine ⟨⟨_,I,?_,ξ,?_,?_,?_,?_⟩⟩
  · obtain ⟨i,hi,hz⟩ := hocc
    obtain ⟨j,hj⟩ := e.surjective ⟨i,by simp [active,hi]⟩
    exact ⟨j,by simp [I,hj,hz]⟩
  · filter_upwards [hp.shifted n z] with t ht j x
    exact (D (e j).val).varied_continuous F y (fun s => sweep n p T z t s)
      (fun i => by unfold sweep slide; fun_prop) (by simpa [sweep] using ht) x
  · intro j x
    simp only [ξ,sweep,slide_zero]
    exact (D (e j).val).varied_continuous F y (shift n p z)
      (fun i => by unfold shift; fun_prop) (by simpa using hp) x
  · intro j hj
    simp only [ξ,sweep,slide_zero,shift_zero]
    exact hplace _ ⟨(Finset.mem_filter.mp (e j).property).2,(Finset.mem_filter.mp hj).2⟩
  · filter_upwards [hw] with t ht
    filter_upwards [ht] with s h
    convert h using 1
    funext x
    unfold moment
    let f := fun i => approachWeight D w U z u t s i *
      ((D i).varied F (sweep n p T z t s) y x)^d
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

namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing
variable {n m r k l l' : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {F G : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {o o' : Fin m → ℕ} {z : Fin m} {p : Fin m → ℝ} {u : ℝ}
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
def ScaledTwists (hn : 3 ≤ n) (hR : Regular n R) (F : Fin m → Label n A)
    (D : Fin k → Order n r (Fin m)) (h₅ : 5 ≤ n) (hr : 4 ≤ r)
    (hk : 0 < k) (hg : ∀ i, (D i).legal F) :=
  ∃ B : ℕ, ∀ x : Fin m → ℝ, (∀ i, ∃ b : ℕ, B ≤ b ∧ x i = (b:ℝ)⁻¹) →
    ∃ G : Fin m → Label n A, ∃ hm : ∀ i, (F i).MatchesAt (G i) (x i),
      (∀ i, (G i).First) ∧
      ScaledTest G D hn hR h₅ (by omega) hk (fun i => (hg i).relabel hm)

theorem StringOf.scaled_result (J : StringOf F D l' U o' E' w') (H : StringOf F D l T o E w)
    (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hr : 4 ≤ r) (hl : l+2 < r) (hl' : l'+2 < r)
    (dl : n ∣ l) (dl' : n ∣ l') (hd : Disjoint U T)
    (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (hg : ∀ i, (D i).legal F) (hu : Mirror.Generic u)
    (h₁ : Locked n U o' u p) (h₂ : Locked n T o (u+1) p)
    (h₃ : Lift n (units n (p z)) (u+M n+3/2)) (hk : 0 < k)
    (hw : ScaledTwists hn hR F D h₅ hr hk hg) (d : ℕ) {target : space n → ℝ}
    (hocc : ∃ i, surviving D (w' * w) z U i)
    (hplace : ∀ i, surviving D (w' * w) z U i → ∃ P : Placement n, ∀ g, P.Align g →
      ∀ x, (D i).varied F p (specialized F p) x = target (action n g⁻¹ x)) :
    Nonempty (ResidueData hn hR d u target) := by
  obtain ⟨B,hB⟩ := hw
  have hy := specialized_ne h₅ hu hall hc h₁ h₂
  refine scaled_inner_residues (T := T) (final_regular hu hall h₁ h₂ h₃) hocc hplace
    (J.scaled_approach H h₅ hr hl hl' dl dl' hd hz hall hc hg hu h₁ h₂ h₃ B _ hy ?_)
  intro y h
  obtain ⟨G,hm,hM,hprop⟩ := hB y h
  exact ⟨G,hm,(J.relabel hm).scaled_two (H.relabel hm) h₅ hr (by omega) (by omega) hd
    (hprop.band_first h₆ hM d)⟩

end Polygon.Transfer.Shear.Order
