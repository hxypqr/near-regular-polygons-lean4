import Polygon.OrbitCylinderTrack

/-! # Development of a complete lifted return from the physical wall labels -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray Core
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F G : Room}
    {s u v x y : ℝ} {i k l : Fin n} {p q : Plane}

lemma Bounds.sum (h : Bounds i p q) : Core.normal i = p + q := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Core.normal,add_comm]

lemma normal_difference (hi : Panel j a F s i) (hk : Panel j a F (-s) k) :
    Core.normal i - Core.normal k = (s*circumference n j) • F.Y := by
  rw [Bounds.sum hi,Bounds.sum hk]
  have hc : circumference n j = 2 * (half n j a + half n j (!a)) := by
    rw [half_sum]
    ring
  rw [hc]
  simp only [Room.locate]
  module

lemma period_develop (hn : 5 ≤ n) (hi : Panel j a F s i) (hk : Panel j a F (-s) k)
    (p : Plane) :
    develop (Core.loop i k 0 n) p = p + (s*n*circumference n j) • F.Y := by
  rw [Core.full hn,normal_difference hi hk,smul_smul]
  rw [show (n:ℝ)*(s*circumference n j) = s*n*circumference n j by ring]

theorem return_word (hn : 5 ≤ n) (hF : Has n j a F) (hs : switch s) :
    ∃ w : List (Fin n), Track n j s a F w a F ∧ w.length = 2*n ∧
      ∀ p, develop w p = p + (s*n*circumference n j) • F.Y := by
  obtain ⟨i,hi⟩ := panel_exists hn hF hs
  obtain ⟨k,hk⟩ := panel_exists hn hF hs.opposite
  exact ⟨_,track_period hi hk,loop_size ..,period_develop hn hi hk⟩

end Polygon.Transfer.Shear.Axis.Strips.Wrap
