import Polygon.OrbitHexWavePatchModel

/-! Equal-time slices of the true wave trace, with every local factor
replaced by the finite sum of the corresponding corner operators. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Transfer OrbitMark OrbitFactor

variable {C D : Cutoff} {K : Body} {v : Fin 6 → Plane} {R r δ : ℝ}

def Resolution.slice (P : Resolution K v R r) (hc : Away C) (h δ t : ℝ) : Operators Ambient :=
  ∑ i, padded (P.Q i) (localCos (P.Q i) hc t h δ) * (P.m i).multiplier

lemma restrict_power (K : Body) (T : Operators (Mass K)) (n : ℕ) :
    restrictTo K ((padded K T)^n) = T^n := by
  have he (x : Mass K) : ((padded K T)^n) x.val = ((T^n) x).val := by
    induction n with
    | zero => rw [pow_zero,pow_zero];rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change padded K T ((padded K T ^ n) x.val) = (T ((T^n) x)).val
      rw [ih,padded_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  ext1 x
  change (closed K).orthogonalProjectionOnto ((padded K T ^ n) x.val) = _
  rw [he,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem Resolution.power (P : Resolution K v R r) (hc : Away C) (h t : ℝ) (n : ℕ)
    (hr : 0 < r) (hd : 0 < δ) (ht : r+(|t|+δ) ≤ R) :
    restrictTo K (P.slice hc h δ t ^ n) = travel K hc h δ t ^ n := by
  rw [Resolution.slice,← P.formula hc h t hr hd ht,restrict_power]
  rfl

def singleStep (t : ℝ) : Step :=
  ⟨t,1,fun _ => ⟨fun _ => 1,(measurable_const).aestronglyMeasurable,
    ae_of_all _ fun _ => norm_one.le⟩,ae_of_all _ fun _ => by simp⟩

lemma repeat_time (n : ℕ) (t : ℝ) :
    time (List.replicate n (singleStep t)) = (n:ℝ)*t := by
  induction n with
  | zero => simp [time]
  | succ n ih =>
    rw [List.replicate_succ,time,ih,Nat.cast_succ]
    change t + _ = _
    ring

lemma repeat_roll (K : Body) (F : ℝ → Operators (Mass K)) (n : ℕ) (t : ℝ) :
    roll K F (List.replicate n (singleStep t)) = F t ^ n := by
  induction n with
  | zero => simp [roll]
  | succ n ih => rw [List.replicate_succ,roll,ih,pow_succ'];rfl

theorem power_residual {B : Body} (hn : 3 ≤ 6) (hR : Regular 6 B)
    (H : Surrounds D C) (hd : 0 < δ) (x : space 6) (L t : ℝ) (n : ℕ)
    (ht : (n:ℝ)*t = L) :
    Residual hn hR C x (fun h s => raw hn hR C L h (s • x) -
      bandTrace (moving hn hR x h s) C h (travel (moving hn hR x h s) H.away h δ t ^ n)) := by
  obtain ⟨M,hM⟩ := H.roll_estimate hd n
  refine ⟨M,?_⟩
  filter_upwards [hM,self_mem_nhdsWithin] with h hB hh s hs
  change 0 < h at hh
  let K := moving hn hR x h s
  refine ⟨_,hB K (List.replicate n (singleStep t)) (by simp),?_⟩
  rw [bandTrace_sub K C hh,physical_trace,repeat_roll K (travel K H.away h δ)]
  unfold bandTrace
  rw [H.resolve,repeat_time,ht]
  rfl

end Polygon.Hexagon.Packet.Spectral.Charts
