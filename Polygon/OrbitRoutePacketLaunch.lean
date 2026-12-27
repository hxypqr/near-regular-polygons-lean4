import Polygon.OrbitRouteFlatDisk

/-! # The initial chart, including packet centers just outside the body -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Set Real OrbitMark Transfer.Ray Metric Filter Topology
variable {n : ℕ} [NeZero n] {z : space n} {K : Body}
    {p q x y ξ v : Plane} {i : Fin n} {r a B t : ℝ}

theorem Arena.tangent_endpoint (H : Arena z K) (hp : p ∈ edge z i) (hv : ‖v‖ = 1)
    (hf : face z i v = 0) : ∃ (s : ℝ) (j : Fin n), 0 ≤ s ∧ line p v s = point j z := by
  classical
  obtain ⟨M,hM⟩ := K.compact.exists_bound_of_continuousOn
    (continuous_const.dist continuous_id : Continuous (fun u => dist p u)).continuousOn
  have h₀ : 0 ≤ M := le_trans (norm_nonneg _) (hM p (H.member hp))
  let S := Icc (0:ℝ) (M+1) ∩ line p v ⁻¹' K.pts
  have hc : Continuous (line p v) := by unfold line;fun_prop
  have hs : IsCompact S := isCompact_Icc.inter_right (K.compact.isClosed.preimage hc)
  have hn : S.Nonempty := ⟨0,⟨le_rfl,by linarith⟩,by simpa [line] using H.member hp⟩
  obtain ⟨s,⟨hs,hq⟩,hm⟩ := hs.exists_isMaxOn hn continuousOn_id
  change line p v s ∈ K.pts at hq
  have he (s : ℝ) : face z i (line p v s) = 1 := by
    rw [line,map_add,map_smul,hf,H.hit_eq hp,smul_zero,add_zero]
  by_contra! hh
  have hb : line p v s ∈ frontier K.pts := by
    exact ⟨subset_closure hq,fun h => (he s).not_lt ((H.strict _).mp h i)⟩
  obtain ⟨j,hj⟩ := H.frontier_side hb (fun j => hh s j hs.1)
  have hji : j = i := by
    by_contra h
    exact (he s).not_lt (H.hit_strict h hj)
  subst j
  have hnear : ∀ᶠ b in 𝓝 s, ∀ k, face z k (line p v b) ≤ 1 := by
    apply eventually_all.mpr
    intro k
    rcases eq_or_ne i k with rfl|hne
    · exact Eventually.of_forall fun b => (he b).le
    exact (((face z k).continuous_of_finiteDimensional.comp hc).continuousAt.eventually
      (gt_mem_nhds (H.hit_strict hne hj))).mono fun b hb => hb.le
  have heq : dist p (line p v s) = s := by
    rw [dist_comm,dist_eq_norm,line,add_sub_cancel_left,norm_smul,hv,
      Real.norm_of_nonneg hs.1,mul_one]
  have hmax := hM _ hq
  rw [Real.norm_of_nonneg dist_nonneg,heq] at hmax
  obtain ⟨b,hb,hb'⟩ := ((hnear.filter_mono (nhdsWithin_le_nhds (s:=Ioi s))).and
    (Ioo_mem_nhdsGT (by linarith : s < M+1))).exists
  exact hb'.1.not_ge (hm ⟨⟨hs.1.trans hb'.1.le,hb'.2.le⟩,(H.inside _).mpr hb⟩)

namespace Angular.Packet

theorem free_separation (Q : Packet z i B r a x ξ) (ht : 0 ≤ t)
    (hy : y - point (i+1) z ∈ tips z (i+1) B) :
    (r+t)*a/16 ≤ dist (line x (unitDir ξ) t) y ∧
    ∀ p : Plane, dist (line x (unitDir ξ) t) p ≤ r*a/32 →
      ∀ κ η : ℝ, 0 < κ → 0 ≤ η → p ≠ y ∧
        κ*a/32 < ‖κ • unitDir ξ + η • unitDir (p-y)‖ := by
  have hx := dist_pos.mp (Q.radius.trans_le Q.annulus)
  let d := unitDir (x-point (i+1) z)
  let ρ := dist x (point (i+1) z)
  have he : ρ • d + t • unitDir ξ = line x (unitDir ξ) t - point (i+1) z := by
    unfold ρ d
    rw [dist_eq_norm,radial,line]
    abel
  have hh := angular_separation Q.radius Q.annulus ht Q.width.1 Q.width.2
    (unit_norm (sub_ne_zero.mpr hx)) (unit_norm Q.nonzero)
    (Q.outside.separated Q.radius hx) Q.aligned hy
  rw [he,dist_sub_right] at hh
  refine ⟨(div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left Q.annulus _) Q.width.1.le)
    (by norm_num)).trans hh.1,?_⟩
  intro p hp κ η hκ hη
  obtain ⟨hne,hg⟩ := hh.2 (p-point (i+1) z) (by rwa [dist_sub_right]) κ η hκ hη
  refine ⟨fun h => hne (by rw [h]),?_⟩
  rw [show p-point (i+1) z-(y-point (i+1) z) = p-y by abel] at hg
  exact hg

lemma first_clearance (Q : Packet z i B r a x ξ) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (j : Fin n) : (r+t)*a/16 ≤ dist (line x (unitDir ξ) t) (point j z) := by
  refine (Q.free_separation ht ?_).1
  exact ⟨(j,[]),⟨trivial,by change (([] : List (Fin n)).length:ℝ) ≤ 2+8/3*(B+1)
                            simp only [List.length_nil,Nat.cast_zero]
                            linarith⟩,rfl⟩

lemma transverse (Q : Packet z i B r a x ξ) (H : Arena z K) (hB : 0 ≤ B)
    {j : Fin n} (he : x ∈ edge z j) : face z j (unitDir ξ) ≠ 0 := by
  intro hf
  obtain ⟨s,k,hs,hk⟩ := H.tangent_endpoint he (unit_norm Q.nonzero) hf
  have hh := Q.first_clearance hB hs k
  rw [hk,dist_self] at hh
  have hr := Q.radius
  have ha := Q.width.1
  exact (by positivity : 0 < (r+s)*a/16).not_ge hh

end Angular.Packet
end Polygon.Transfer.Shear.Billiard
