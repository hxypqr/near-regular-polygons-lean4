import Polygon.OrbitSpatialRadialProfiles

/-! # Uniform radial integrals with physical radii and both angular parameters -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


open Shear.Billiard Angular CornerRate.Sector.Radial
variable {d : ℝ}



def along (hd : 0 < d) (f : Plane → ℂ) (c y : Plane) (t : ℝ) : ℂ :=
  tickWeight hd t * f (point c y (tick d t))

def radius (d : ℝ) (c y : Plane) (t : ℝ) := exp (tick d t) * dist y c

lemma unfold_mixed (W V : Slab) (hd : 0 < d) (f : Plane → ℂ)
    (c y b : Plane) (s a p q T T' h : ℝ) :
    rayIntegral W V hd f T T' h (mixedProfile (c,y,b,s,a,p,q)) =
    ∫ t in (0:ℝ)..1, along hd f c y t * W.planar (chord (radius d c y t) s a) h p T *
      V.planar (dist (point c y (tick d t)) b) h q T' := by
  simp only [rayIntegral,mixedProfile,rayMask,pMark,qMark,Radial.p,Radial.q,rayLeg,
    fstLeg,sndLeg,distance_cone,distance_flat,radius,along]

lemma unfold_twin (W V : Slab) (hd : 0 < d) (f : Plane → ℂ)
    (c y : Plane) (s a s' b p q T T' h : ℝ) :
    rayIntegral W V hd f T T' h (twinProfile (c,y,s,a,s',b,p,q)) =
    ∫ t in (0:ℝ)..1, along hd f c y t * W.planar (chord (radius d c y t) s a) h p T *
      V.planar (chord (radius d c y t) s' b) h q T' := by
  simp only [rayIntegral,twinProfile,rayMask,pMark,qMark,Radial.p,Radial.q,rayLeg,
    fstLeg,sndLeg,distance_cone,radius,along]

lemma along_continuous (hd : 0 < d) {f : Plane → ℂ} (hf : Continuous f) (c y : Plane) :
    Continuous (along hd f c y) := by
  have ht := (tickWeight_smooth hd).continuous
  unfold along point tick
  fun_prop

lemma along_bound (hd : 0 < d) {f : Plane → ℂ} (hf : Continuous f)
    (hk : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c y : Plane, ∀ t ∈ Ioc (0:ℝ) 1, ‖along hd f c y t‖ ≤ M := by
  obtain ⟨A,ha⟩ := hk.isCompact.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((tickWeight_smooth hd).continuous.continuousOn (s:=Icc (0:ℝ) 1))
  refine ⟨|B| * |A|,by positivity,fun c y t ht => ?_⟩
  rw [along,norm_mul]
  refine mul_le_mul ((hb t ⟨ht.1.le,ht.2⟩).trans (le_abs_self _)) ?_
    (norm_nonneg _) (abs_nonneg _)
  by_cases he : f (point c y (tick d t)) = 0
  · rw [he,norm_zero]; exact abs_nonneg _
  exact (ha _ (subset_tsupport _ he)).trans (le_abs_self _)

end Polygon.Transfer.NormalForm.Sectors.Radial
