import Polygon.OrbitWordParamConeSectorPoint
import Polygon.OrbitHexWaveRegionSector

/-! # The wave and the sampled jump in one common physical sector chart -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor CornerRate Tangential
open Hexagon.Packet Hexagon.Packet.Spectral
variable {n m : ℕ} [NeZero n] {z : space n} {K : Body}

def centerFrame (z : space n) (i : Fin n) :=
  Region.polarFrame (theta z i) (point (i+1) z)

lemma in_sector (G : Tail.Fan.NormalData K z) (i : Fin n) (x : Plane) :
    x ∈ interior (sector (displaced z) i).pts ↔
      centerFrame z i x ∈ Sector.cone (Tail.Fan.delta z i) := by
  rw [shape G,opening_eq G,sub_sub_cancel]
  rfl

theorem kernel_standard (G : Tail.Fan.NormalData K z) (i : Fin n) (t : ℝ) (x y : Plane) :
    (sector (displaced z) i).kernel t x y =
      Sector.kernel (Tail.Fan.delta z i) t (centerFrame z i x) (centerFrame z i y) :=
  Region.rotated_kernel _ (G.gap i) _ _ (in_sector G i) t x y

theorem Setup.heat {k r : ℕ} [NeZero r] {R : Body} {C : Cutoff}
    {B : CircuitFamily n r k} {hn : 3 ≤ n} {hR : Regular n R} {hc : Away C}
    (S : Setup hn hR hc B) :
    ∀ᶠ z in 𝓝 (0:space n), ∀ i, ∀ t : ℝ, 0 < t → ∀ v : Ambient,
      ∀ᵐ x ∂volume, (∫ s, Weierstrass.coeff t s • (S.wedgeAt z i).wave (S.mesh.m i) s v) x =
        ∫ y, (Sector.kernel (Tail.Fan.delta z (S.mesh.edge i)) t
            (centerFrame z (S.mesh.edge i) x) (centerFrame z (S.mesh.edge i) y) : ℂ) *
          ((S.mesh.m i).multiplier v) y := by
  filter_upwards [Tail.Fan.normal_data hn hR] with z hz i t ht v
  filter_upwards [(S.wedgeAt z i).heat_identity (S.maskBall i) S.positive ht v] with x hx
  simpa only [wedgeAt,kernel_standard hz] using hx

/-- Fourier response of a single signed sheet measured in the common
sector coordinates of the heat kernel. -/
def front (g : Cone.Gate) (e : Bool) (δ : ℝ) (u v : Plane) (h p T : ℝ) :=
  ((↑(2*π*h):ℂ)⁻¹ * phase ((p/h)*(‖u‖ + ‖v‖ - T))) *
    ((√(‖v‖*‖u‖))⁻¹ • g.moving (π - δ,
      Cone.signedAngle (Sector.azimuth u) (Sector.azimuth v) e) ‖v‖ ‖u‖ h p)

variable (D : Circuit n (m+1))

def wall (j : Fin (m+1)) := (D.legs j).start - 1

def backPoint (z : space n) (X : Fin (m+1) → Plane) (j : Fin (m+1)) :=
  Cone.unfoldPoint z (D.legs (j-1)).word.reverse (X (j-1))

def internal (z : space n) (X : Fin (m+1) → Plane) : Prop :=
  ∀ j, backPoint D z X j ∈ interior (sector (displaced z) (wall D j)).pts ∧
    X j ∈ interior (sector (displaced z) (wall D j)).pts

def chartPulse (z : space n) (G : Cone.Gates m) (T : Arms m)
    (h : ℝ) (f : Arms m) (X : Fin (m+1) → Plane) (j : Fin (m+1)) (e : Bool) :=
  front (G j e) e (Tail.Fan.delta z (wall D j))
    (centerFrame z (wall D j) (backPoint D z X j)) (centerFrame z (wall D j) (X j)) h (f j) (T j)

theorem chartPulse_eq (H : Tail.Fan.NormalData K z) (G : Cone.Gates m) (T : Arms m)
    (h : ℝ) (f : Arms m) (X : Fin (m+1) → Plane) (hi : internal D z X) :
    chartPulse D z G T h f X = Cone.sitePulse D z G T h f X := by
  funext j e
  let i := wall D j
  have haj : i+1 = (D.legs j).start := sub_add_cancel _ _
  have he (x) : centerFrame z i x = frame (theta z i) (x - point (D.legs j).start z) := by
    rw [centerFrame,Region.polarFrame,haj]
  have hu := (in_sector H i _).mp (hi j).1
  have hv := (in_sector H i _).mp (hi j).2
  rw [he] at hu hv
  have hp := pulse_angle H i (Cone.source D z X j) (Cone.target D z X j)
    hu hv (G j e) e ‖Cone.target D z X j‖ ‖Cone.source D z X j‖ h (f j)
  rw [haj] at hp
  unfold chartPulse front
  change _ = Cone.sitePulse D z G T h f X j e
  rw [he,he,LinearIsometry.norm_map,LinearIsometry.norm_map]
  unfold Cone.sitePulse
  dsimp only
  exact congrArg (fun a : ℂ => ((↑(2*π*h):ℂ)⁻¹ *
    phase ((f j/h)*(‖Cone.source D z X j‖ + ‖Cone.target D z X j‖ - T j))) *
      ((√(‖Cone.target D z X j‖*‖Cone.source D z X j‖))⁻¹ • a)) hp.symm

theorem integral_eq (H : Tail.Fan.NormalData K z) (G : Cone.Gates m)
    {s T : Arms m} {p : ℝ} (Y : Chart (lengths D z) T s p) (b : V m → ℂ) (h : ℝ)
    (hi : ∀ x, b x ≠ 0 → internal D z (Cone.sites D z s x)) :
    (∫ x in Y.g '' Y.U, b x * Cone.mix D
      (chartPulse D z G T h (frequency p x) (Cone.sites D z s x))) =
        Cone.siteIntegral D z G Y b h := by
  unfold Cone.siteIntegral
  apply integral_congr_ae
  filter_upwards with x
  by_cases hb : b x = 0
  · simp [hb]
  rw [chartPulse_eq D H _ _ _ _ _ (hi x hb)]

end Polygon.Transfer.NormalForm.Sectors
