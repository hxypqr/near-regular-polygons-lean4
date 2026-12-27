import Polygon.OrbitHexWindowExactClock

/-! # Recover every original site and the exact elapsed times after erasure -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

variable {n : ℕ} {E : Finset (Fin (n+1))} {T : Window.Schedule (n+1)}

structure Synced (E : Finset (Fin (n+1))) (T : Window.Schedule (n+1)) where
  sites : Fin (T.degree+1) ≃ Mesh.Kept E
  offset : ℕ
  first : offset = if Fin.last n ∈ E then 1 else 0
  register : ∀ i, tick T.cuts i.val = (sites i).val.val + 1 + offset

lemma tick_next (T : Window.Schedule (n+1)) (i : Fin T.degree) :
    tick T.cuts i.succ.val = tick T.cuts i.val + (T.label i.succ).width := by
  have hi : i.succ.val < T.cuts.length := by rw [T.length_eq];exact i.succ.isLt
  rw [tick,tick,List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append,
    Window.Schedule.label,List.getD_eq_getElem _ _ hi]
  simp

lemma tick_first (T : Window.Schedule (n+1)) : tick T.cuts 0 = (T.label 0).width := by
  have hi : 0 < T.cuts.length := by rw [T.length_eq];omega
  rw [tick,List.take_succ_eq_append_getElem hi,Window.Schedule.label,Fin.val_zero,
    List.getD_eq_getElem _ _ hi]
  simp

lemma tick_last (T : Window.Schedule (n+1)) : tick T.cuts T.degree = n+1 := by
  rw [tick,← T.length_eq,List.take_length,T.duration]

lemma tick_strict (T : Window.Schedule (n+1)) :
    StrictMono fun i : Fin (T.degree+1) => tick T.cuts i.val := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [tick_next,Fin.val_castSucc]
  have h := (width_bounds (T.label i.succ)).1
  omega

theorem registers_sync {p : Hold} (h : Registers p (erased E) T.cuts)
    (hp : p.width = if Fin.last n ∈ E then 1 else 0) : Nonempty (Synced E T) := by
  have hf (i : Fin (T.degree+1)) :
      ∃ j : Mesh.Kept E, tick T.cuts i.val = j.val.val + 1 + p.width := by
    obtain ⟨j,hj,ht⟩ := (h _).mp ⟨i.val,by rw [T.length_eq];exact i.isLt,rfl⟩
    exact ⟨⟨j,by simpa [erased] using hj⟩,ht⟩
  choose f he using hf
  have hi : Function.Injective f := by
    intro i j hij
    exact (tick_strict T).injective (by rw [he,he,hij])
  have hs : Function.Surjective f := by
    intro j
    have hj := (Finset.mem_sdiff.mp j.property).2
    obtain ⟨i,hi',hu⟩ := (h _).mpr ⟨j.val,by simp [erased,hj],rfl⟩
    rw [T.length_eq] at hi'
    refine ⟨⟨i,hi'⟩,Subtype.ext (Fin.ext ?_)⟩
    have he' := he ⟨i,hi'⟩
    dsimp only at he'
    omega
  exact ⟨⟨Equiv.ofBijective f ⟨hi,hs⟩,_,hp,he⟩⟩

namespace Synced
variable (A : Synced E T)

lemma distance_next (i : Fin T.degree) :
    (A.sites i.succ).val.val = (A.sites i.castSucc).val.val + (T.label i.succ).width := by
  have h₁ := A.register i.succ
  have h₂ := A.register i.castSucc
  rw [tick_next] at h₁
  rw [Fin.val_castSucc] at h₂
  omega

lemma distance_seam :
    (A.sites 0).val.val + (n+1) =
      (A.sites (Fin.last T.degree)).val.val + (T.label 0).width := by
  have h₁ := A.register 0
  have h₂ := A.register (Fin.last T.degree)
  rw [Fin.val_zero,tick_first] at h₁
  rw [Fin.val_last,tick_last] at h₂
  omega

end Synced
end Polygon.Transfer.NormalForm.Sectors

