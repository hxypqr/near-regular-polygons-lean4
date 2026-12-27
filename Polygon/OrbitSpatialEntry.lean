import Polygon.OrbitArmInterceptRoutes
import Polygon.OrbitWordParamConeInterior

/-! # Entry of every actual selected leg into both incident sectors -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark OrbitFactor Billiard NormalForm.Sectors
variable {n m k : ℕ} [NeZero n] {R : Body}

theorem entry_back (hn : 3 ≤ n) (hR : Regular n R) (L : Leg n) (hw : L.word ≠ [])
    (hL : Trajectory (body hn hR 0) L 0) :
    ∃ t : ℝ, 0 < t ∧ point L.finish 0 + t • incoming L ∈ interior (body hn hR 0).pts := by
  let Q : Leg n := ⟨L.finish,L.start,L.word.reverse,by
    rw [← sub_ne_zero]
    change incoming L ≠ 0
    exact norm_ne_zero_iff.mp ((incoming_norm hn L).trans_ne (length_ne L))⟩
  have hA := (Billiard.nearby hn hR).self_of_nhds
  have hq : Q.word ≠ [] := by simpa [Q] using hw
  have h : Through Q 0 := Cuts.reverse hA ((Billiard.physical hA L hw).mp hL)
  exact Trip.enters ((Billiard.physical hA Q hq).mpr h)

theorem Core.Routes.inward {A : Piece n → Prop} {h₅ : 5 ≤ n} {hR : Regular n R}
    {S : Selection n A (Fin (m+1))} {O : Fin k → Order n (m+1) (Fin (m+1))}
    (H : Core.Routes hR h₅ S O) (hm : 3 ≤ m+1) (hk : 0 < k)
    (hl : ∀ i, (O i).legal S.F) (i : Fin k) :
    NormalForm.Sectors.inward ((Order.family O S h₅ hm hk hl).circuits i) := by
  let D := (Order.family O S h₅ hm hk hl).circuits i
  have h₃ : 3 ≤ n := by omega
  have hL (j) : Trajectory (body h₃ hR 0) (D.legs j) 0 := H.stable.self_of_nhds i j
  have hw (j) : (D.legs j).word ≠ [] := by
    have hc := (O i).isCopy h₅ S j
    intro he
    have hh := hc.hits.symm
    change ((O i).legs h₅ S j).word = [] at he
    rw [he,List.length_nil,List.length_eq_zero_iff] at hh
    exact (S.F _).hits h₅ (S.pos _) hh
  apply inward_of_entry D h₃ hR
  · intro j
    rw [← D.joins j]
    exact entry_back h₃ hR _ (hw _) (hL _)
  · exact fun j => Trip.enters (hL j)

end Polygon.Transfer.Shear
