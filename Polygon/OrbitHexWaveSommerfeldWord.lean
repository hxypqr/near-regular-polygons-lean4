import Polygon.OrbitHexWaveSommerfeldAssembly
import Polygon.OrbitHexWaveSommerfeldTransport
import Polygon.OrbitHexWaveSommerfeldFourth
import Polygon.OrbitHexWaveSommerfeldFormula

/-! Actual image and diffraction operators associated with prescribed
spatial masks. The bounds are uniform in the individual word. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology Tail Tail.Fan Transfer OrbitMark OrbitFactor Window
open scoped InnerProductSpace

variable {C D : Cutoff} {K : Body} {p : space 6} {ρ h t : ℝ} {A : Layout}

/-- A single input patch in a physical chart. -/
def Layout.patch (A : Layout) (p : space 6) (hd : Away D) (h ρ t : ℝ)
    (i : Fin A.count) : Operators Ambient :=
  Region.explicitWindow (delta p (A.edge i)) (Region.chart p (A.edge i)) (A.m i) hd h ρ t

theorem Layout.Valid.patch_eq (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hρ : 0 < ρ) (ht : |t| < ρ)
    (hd : Away D) (h : ℝ) (i : Fin A.count) :
    A.patch p hd h ρ t i = padded K (travel K hd h ρ t) * (A.m i).multiplier := by
  obtain ⟨Q,hQ,hg⟩ := H.2.2 i
  have hu : ρ + (|t|+ρ) ≤ 3*ρ := by linarith
  rw [Layout.patch,Region.physical_window N (A.edge i) (H.1 i) hρ hρ,
    (Region.sector_near hQ).window (H.1 i) hρ hρ hu hd h]
  exact (hg.padded_local (H.1 i) hρ hρ hu hd h).symm

theorem Layout.Valid.patch_norm (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hρ : 0 < ρ) (ht : |t| < ρ)
    (hd : Away D) (h : ℝ) (i : Fin A.count) :
    ‖A.patch p hd h ρ t i‖ ≤ Window.mass hd := by
  rw [H.patch_eq N hρ ht]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (A.m i).multiplier_bound).trans ?_
  exact (padded_bound _ _).trans (travel_norm hd K h ρ t)

theorem Layout.Valid.patch_pair (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hρ : 0 < ρ) (ht : |t| < ρ)
    (hd : Away D) {M : ℝ} (hm : Budget M (fun i => ‖coeff K hd h ρ t i‖^4))
    (i j : Fin A.count) : Square (A.patch p hd h ρ t i * A.patch p hd h ρ t j) M := by
  rw [H.patch_eq N hρ ht,H.patch_eq N hρ ht,← mul_assoc]
  have hu := (double_square (Window.diagonal K hd h ρ t) hm (A.m i).multiplier).right
    (A.m j).multiplier
  have hb (l : Fin A.count) : ‖(A.m l).multiplier‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (A.m l).multiplier_bound
  have hx := (tsum_nonneg (fun l => by positivity : ∀ l, 0 ≤ ‖coeff K hd h ρ t l‖^4)).trans hm.2
  intro ι b
  refine ⟨(hu ι b).1,(hu ι b).2.trans ?_⟩
  exact (mul_le_of_le_one_left (by positivity) (hb j)).trans (mul_le_of_le_one_left hx (hb i))

def Layout.word (A : Layout) (p : space 6) (hc : Away C) (hd : Away D)
    (h ρ t : ℝ) (n : ℕ) : (Fin (n+1) → Fin A.count) → Operators Ambient :=
  chain (A.patch p hd h ρ t) (A.patch p hc h ρ 0) n

theorem Layout.Valid.word_bound (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hρ : 0 < ρ) (ht : |t| < ρ)
    (hc : Away C) (hd : Away D) {n : ℕ} (hn : 4 ≤ n)
    {P : ℝ} (hm : Budget (P/h^2) (fun i => ‖coeff K hd h ρ t i‖^4))
    (w : Fin (n+1) → Fin A.count) :
    TraceBound (A.word p hc hd h ρ t n w)
      (((P+(Window.mass hd ^ (n-4) * Window.mass hc)^2*P)/2)/h^2) := by
  have hx := (tsum_nonneg (fun l => by positivity : ∀ l, 0 ≤ ‖coeff K hd h ρ t l‖^4)).trans hm.2
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hr
  subst n
  rw [Nat.add_sub_cancel]
  have hs := trace_chain hx (mass_nonneg hd) (H.patch_norm N hρ ht hd h)
    (H.patch_norm N hρ (t:=0) (by rwa [abs_zero]) hc h)
    (H.patch_pair N hρ ht hd hm) r w
  rw [show ((P+(Window.mass hd ^ r * Window.mass hc)^2*P)/2)/h^2 =
      (P/h^2+(Window.mass hd ^ r * Window.mass hc)^2*(P/h^2))/2 by ring]
  exact hs

end Polygon.Hexagon.Packet.Spectral.Charts

