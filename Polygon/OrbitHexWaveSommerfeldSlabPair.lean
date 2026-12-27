import Polygon.OrbitHexWaveSommerfeldSlabGap
import Polygon.OrbitHexWaveSommerfeldSlabTrace

/-! Absolute convergence and uniform bounds for genuine smooth sector words. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology Set Tail Tail.Fan Transfer NormalForm.Cone OrbitMark OrbitFactor Window

variable {K : Body} {C D : Cutoff} {W : Slab} {p : space 6} {h ρ t : ℝ} {A : Layout}

def Layout.route (A : Layout) (p : space 6) (W : Slab) (C D : Cutoff) (h t : ℝ)
    (n : ℕ) : (Fin (n+1) → Fin A.count) → Operators Ambient :=
  chain (A.slab p W D h t) (A.slab p W C h t) n

namespace Layout.Valid

lemma slab_norm (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hw : W.hi < 2*ρ) (hh : 0 < h)
    (hd : Away D) (i : Fin A.count) :
    ‖A.slab p W D h t i‖ ≤ Window.cap W hd := by
  rw [H.slab_eq N hw hd hh]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (A.m i).multiplier_bound).trans ?_
  exact (padded_bound _ _).trans (smooth_norm W hd K h t)

lemma slab_pair (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hw : W.hi < 2*ρ) (hh : 0 < h)
    (hd : Away D) {M : ℝ} (hm : Budget M (fun i => ‖smoothCoeff K W hd h t i‖^4))
    (i j : Fin A.count) : Square (A.slab p W D h t i * A.slab p W D h t j) M := by
  rw [H.slab_eq N hw hd hh,H.slab_eq N hw hd hh,← mul_assoc]
  have hu := (double_square (smooth_diagonal K W hd h t) hm (A.m i).multiplier).right
    (A.m j).multiplier
  have hb (l : Fin A.count) : ‖(A.m l).multiplier‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (A.m l).multiplier_bound
  have hx := (tsum_nonneg (fun l => by positivity : ∀ l, 0 ≤ ‖smoothCoeff K W hd h t l‖^4)).trans hm.2
  intro ι b
  refine ⟨(hu ι b).1,(hu ι b).2.trans ?_⟩
  exact (mul_le_of_le_one_left (by positivity) (hb j)).trans (mul_le_of_le_one_left hx (hb i))

lemma slab_bound (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hw : W.hi < 2*ρ) (hh : 0 < h)
    (hc : Away C) (hd : Away D) {n : ℕ} (hn : 4 ≤ n)
    {P : ℝ} (hm : Budget (P/h^2) (fun i => ‖smoothCoeff K W hd h t i‖^4))
    (w : Fin (n+1) → Fin A.count) :
    TraceBound (A.route p W C D h t n w)
      (((P+(Window.cap W hd ^ (n-4) * Window.cap W hc)^2*P)/2)/h^2) := by
  have hx := (tsum_nonneg (fun l => by positivity : ∀ l, 0 ≤ ‖smoothCoeff K W hd h t l‖^4)).trans hm.2
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hr
  subst n
  rw [Nat.add_sub_cancel]
  have hs := trace_chain hx (cap_nonneg W hd) (slab_norm H N hw hh hd (t:=t))
    (slab_norm H N hw hh hc (t:=t))
    (slab_pair H N hw hh hd hm) r w
  rw [show ((P+(Window.cap W hd ^ r * Window.cap W hc)^2*P)/2)/h^2 =
      (P/h^2+(Window.cap W hd ^ r * Window.cap W hc)^2*(P/h^2))/2 by ring]
  exact hs

end Layout.Valid
end Polygon.Hexagon.Packet.Spectral.Charts

