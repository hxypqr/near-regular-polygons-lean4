import Polygon.OrbitHexWaveSommerfeldReach
import Polygon.OrbitHexWaveSommerfeldLinks

/-! Locality with an independently chosen time aperture. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology Tail Tail.Fan Transfer OrbitMark OrbitFactor Window

variable {C D : Cutoff} {K : Body} {p : space 6} {ρ h t δ : ℝ} {A : Layout}

theorem Layout.Valid.patch_short (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hρ : 0 < ρ) (ht : |t| < ρ) (hδ : 0 < δ) (hle : δ ≤ ρ)
    (hd : Away D) (h : ℝ) (i : Fin A.count) :
    A.patch p hd h δ t i = padded K (travel K hd h δ t) * (A.m i).multiplier := by
  obtain ⟨Q,hQ,hg⟩ := H.2.2 i
  have hu : ρ + (|t|+δ) ≤ 3*ρ := by linarith
  rw [Layout.patch,Region.physical_window N (A.edge i) (H.1 i) hρ hδ,
    (Region.sector_near hQ).window (H.1 i) hρ hδ hu hd h]
  exact (hg.padded_local (H.1 i) hρ hδ hu hd h).symm

def Realizes (A : Layout) (K : Body) (p : space 6) (δ t : ℝ) : Prop :=
  (∀ {D : Cutoff} (hd : Away D) (h : ℝ) (i : Fin A.count),
    A.patch p hd h δ t i = padded K (travel K hd h δ t) * (A.m i).multiplier) ∧
  (∀ {D : Cutoff} (hd : Away D) (h : ℝ) (i : Fin A.count),
    A.patch p hd h δ 0 i = padded K (travel K hd h δ 0) * (A.m i).multiplier)

theorem Layout.Valid.realizes (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hρ : 0 < ρ) (ht : |t| < ρ)
    (hδ : 0 < δ) (hle : δ ≤ ρ) : Realizes A K p δ t :=
  ⟨fun {_} => H.patch_short N hρ ht hδ hle,
    fun {_} => H.patch_short N hρ (t:=0) (by rwa [abs_zero]) hδ hle⟩

namespace Realizes
lemma patch_norm (H : Realizes A K p δ t)
    (hd : Away D) (h : ℝ) (i : Fin A.count) :
    ‖A.patch p hd h δ t i‖ ≤ Window.mass hd := by
  rw [H.1 hd h]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (A.m i).multiplier_bound).trans ?_
  exact (padded_bound _ _).trans (travel_norm hd K h δ t)

lemma patch_pair (H : Realizes A K p δ t)
    (hd : Away D) {M : ℝ} (hm : Budget M (fun i => ‖coeff K hd h δ t i‖^4))
    (i j : Fin A.count) : Square (A.patch p hd h δ t i * A.patch p hd h δ t j) M := by
  rw [H.1 hd h,H.1 hd h,← mul_assoc]
  have hu := (double_square (Window.diagonal K hd h δ t) hm (A.m i).multiplier).right
    (A.m j).multiplier
  have hb (l : Fin A.count) : ‖(A.m l).multiplier‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (A.m l).multiplier_bound
  have hx := (tsum_nonneg (fun l => by positivity : ∀ l, 0 ≤ ‖coeff K hd h δ t l‖^4)).trans hm.2
  intro ι b
  refine ⟨(hu ι b).1,(hu ι b).2.trans ?_⟩
  exact (mul_le_of_le_one_left (by positivity) (hb j)).trans (mul_le_of_le_one_left hx (hb i))

lemma word_bound (H : Realizes A K p δ t)
    (hc : Away C) (hd : Away D) {n : ℕ} (hn : 4 ≤ n)
    {P : ℝ} (hm : Budget (P/h^2) (fun i => ‖coeff K hd h δ t i‖^4))
    (w : Fin (n+1) → Fin A.count) :
    TraceBound (A.word p hc hd h δ t n w)
      (((P+(Window.mass hd ^ (n-4) * Window.mass hc)^2*P)/2)/h^2) := by
  have hx := (tsum_nonneg (fun l => by positivity : ∀ l, 0 ≤ ‖coeff K hd h δ t l‖^4)).trans hm.2
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hr
  subst n
  rw [Nat.add_sub_cancel]
  have hs := trace_chain hx (mass_nonneg hd) (patch_norm H hd h)
    (patch_norm (t:=0) (A:=A) (K:=K) (δ:=δ) (p:=p) ⟨H.2,H.2⟩ hc h)
    (patch_pair H hd hm) r w
  rw [show ((P+(Window.mass hd ^ r * Window.mass hc)^2*P)/2)/h^2 =
      (P/h^2+(Window.mass hd ^ r * Window.mass hc)^2*(P/h^2))/2 by ring]
  exact hs

end Realizes
end Polygon.Hexagon.Packet.Spectral.Charts

