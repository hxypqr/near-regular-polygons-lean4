import Polygon.WaveMirrorPole

/-! The two possible closing chord placements after the side-side residue.
At the specified chord pole the intended term has order two, while the other
placement contributes zero to the double residue. -/
noncomputable section
namespace Polygon.Wave.Pole
open Real Filter
open scoped Topology

variable {β A M u : ℝ}

/-- Put `v = u+1` and `w = u+M+3/2+t`. The chord parameter `q` is ±1/2. -/
def chord (β A M u q t : ℝ) :=
  let w := u+M+3/2+t
  weight β A (u+1+M) (w+M+q) * weight β A (w-q) u

lemma chord_positive (hM : β*M = π) (u t : ℝ) :
    chord β A M u (1/2) t =
      link β A (u+1) (u+1+1+t) * link β A u (u+1+t) := by
  unfold chord
  dsimp only
  rw [show u+M+3/2+t+M+1/2 = u+1+1+t+2*M by ring,
    show u+M+3/2+t-1/2 = u+1+t+M by ring,
    weight_period hM, translated hM, translated hM, link_symm β A (u+1+t) u]

lemma chord_negative (hM : β*M = π) (u t : ℝ) :
    chord β A M u (-1/2) t =
      link β A (u+1) (u+1+t) * link β A u (u+2+t) := by
  unfold chord
  dsimp only
  rw [show u+M+3/2+t+M+ -1/2 = u+1+t+2*M by ring,
    show u+M+3/2+t- -1/2 = u+2+t+M by ring,
    weight_period hM, translated hM, translated hM, link_symm β A (u+2+t) u]

theorem chord_double (hM : β*M = π) (hβ : 0 < β) (hs : sin β ≠ 0)
    (hg : cos (β*(u+1+u)) ≠ cos β)
    (hg' : cos (β*(u+1+1+(u+1))) ≠ cos β) :
    Tendsto (fun t => t^2 * chord β A M u (1/2) t) (𝓝[≠] 0) (𝓝 ((residue β A)^2)) := by
  rw [sq]
  apply ((simple_link (A := A) hβ hs (u+1) hg').mul (simple_link (A := A) hβ hs u hg)).congr'
  filter_upwards with t
  rw [chord_positive hM]
  ring

theorem chord_other (hM : β*M = π) (hβ : 0 < β) (hs : sin β ≠ 0)
    (hg : cos (β*(u+1+(u+1))) ≠ cos β) :
    Tendsto (fun t => t^2 * chord β A M u (-1/2) t) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨c,hc⟩ := link_at_most_simple (A := A) hβ hs u (u+2)
  have h := (regular_link (A := A) hs (u+1) hg).mul hc
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with t
  rw [chord_negative hM]
  ring

end Polygon.Wave.Pole

