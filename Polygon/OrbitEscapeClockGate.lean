import Polygon.OrbitEscapeClock

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

lemma Walls.fold (W : Walls Y S w X J m) (U : Finset (Fin (S.degree+1))) (j) (p : Plane) :
    foldSite 0 (Seam.move 0 m U j p) (m j) = foldSite 0 p (m j) := by
  by_cases hj : j ∈ U
  · rw [Seam.move,if_pos hj]
    cases h : m j with
    | none => rfl
    | some i =>
      have H := Billiard.regular hn hR
      have he := W.hit _ _ h
      apply foldSite_mirror H he p
      intro hp
      have hd : ∀ᶠ t : ℝ in 𝓝 0, X j + t • (p-X j) ∈ R.pts := by
        have hy : Tendsto (fun t : ℝ => X j + t • (p-X j)) (𝓝 0) (𝓝 (X j)) := by
          simpa using (show ContinuousAt (fun t : ℝ => X j + t • (p-X j)) 0 by fun_prop).tendsto
        simp only [H.inside]
        refine eventually_all.mpr fun a => ?_
        by_cases ha : i = a
        · subst a
          exact Eventually.of_forall fun t => by
            simp [map_add,map_smul,map_sub,H.hit_eq he,hp]
        exact ((Billiard.face 0 a).continuous_of_finiteDimensional.continuousAt.tendsto.comp
          hy).eventually (eventually_le_nhds (H.hit_strict ha he))
      obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
        ((W.fixed_variation U j hd).filter_mono nhdsWithin_le_nhds)).exists
      rw [Seam.move,if_pos hj,h] at ht'
      change reflectSide i 0 (X j + t • (p-X j)) = _ at ht'
      rw [← Ray.line,reflect_line,reflect_fixed he,Ray.line,Ray.line,add_right_inj] at ht'
      have hv := smul_right_injective _ ht.ne' ht'
      have hu := reflect_line i 0 (X j) (p-X j) 1
      simpa only [Ray.line,one_smul,add_sub_cancel,reflect_fixed he,hv] using hu
  rw [Seam.move,if_neg hj]
  rfl

namespace Change
variable (A : Change Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m U)
    (W : Walls Y S w X (directSet (Y.A.edge ∘ w) (elapsed P S) X) m)
    (I : Mesh.Seed P S (Y.A.edge ∘ w) X l)

include W A in
lemma same_clock (F : Mobile Y Z) (I' : Mesh.Seed P S (Y.A.edge ∘ w) X (A.label l)) :
    I'.clock F rfl m = I.clock F rfl m := by
  funext t
  rw [Seed.clock_eq,Seed.clock_eq]
  apply congrArg (weight m * ·)
  apply congrArg Complex.re
  apply Finset.prod_congr rfl
  intro j _
  change (F.G.m 0 (w j)).f (foldSite 0
    ((CornerPlan.plan _ _ _ (A.relabel I.hl)).arriveAt (fun _ => t) j) (m j)) =
    (F.G.m 0 (w j)).f (foldSite 0
      ((CornerPlan.plan _ _ _ I.hl).arriveAt (fun _ => t) j) (m j))
  rw [A.axis W I.hl,W.fold]

end Change

namespace Clock

open Stage

variable {ℓ η : ℝ} {ρ : Accuracy P} (p : Spot Y Z ℓ η ρ S w)
    (F : Mobile Y Z) (m : Fin (S.degree+1) → Option (Fin n))

def sites (I : Mesh.Seed P S (Y.A.edge ∘ w) p.center l) (t : ℝ) (j : Fin (S.degree+1)) :=
  foldSite 0 (I.G.arriveAt (fun _ => t) j) (m j)

def mass (l : Fin (S.degree+1) → Beam.Image) : ℝ :=
  if I : Mesh.Seed P S (Y.A.edge ∘ w) p.center l then ∫ t, I.clock F rfl m t else 0

lemma value (I : Mesh.Seed P S (Y.A.edge ∘ w) p.center l)
    (hf : ∀ i, ¬Y.nearTip ℓ (w i)) (t : ℝ) :
    I.clock F rfl m t = weight m * F.gateProduct ℓ 0 (sites p m I t) w := by
  rw [Seed.clock_eq]
  congr 1
  change (∏ j, (F.G.m 0 (w j)).f (sites p m I t j)).re = _
  choose a _ ha using fun j => F.G.values 0 (w j) (sites p m I t j)
  simp only [Mobile.gateProduct,Mobile.outside,if_neg (hf _),ha,
    ← Complex.ofReal_prod,Complex.ofReal_re]

lemma bound (I : Mesh.Seed P S (Y.A.edge ∘ w) p.center l) {t : ℝ}
    (ht : I.clock F rfl m t ≠ 0) (hm : Sheet p m) : |t| ≤ p.d := by
  rw [Seed.clock_eq] at ht
  have hg := gate_active F F.ready.self_of_nhds (v:=I.G.arriveAt (fun _ => t))
    (w:=w) (m:=m) (fun h => right_ne_zero_of_mul ht (congrArg Complex.re h)) 0
  have hd := mem_closedBall.mp (p.support 0 hg)
  have he : dist (I.G.arriveAt (fun _ => t) 0) (p.center 0) ≤ p.d := by
    cases e : m 0 with
    | none => rwa [e,foldSite] at hd
    | some i =>
      rw [e,foldSite] at hd
      split at hd
      · exact hd
      rwa [arena_mirror_dist (hm.1 _ _ e)] at hd
  simpa only [arriveAt,dist_eq_norm,add_sub_cancel_left,norm_smul,I.located.unit,
    mul_one,Real.norm_eq_abs] using he

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
