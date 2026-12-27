import Polygon.OrbitShearPathLeg

/-! The motion on the concrete reflection lists agrees everywhere
with the motion of the nested path. This supplies both moving endpoint
identities in Label.Motion, along with the atlas-derived isolation. -/
noncomputable section
namespace Polygon.Transfer.Shear.Path
open Real Filter Topology OrbitMark OrbitMark.Closing
variable {n b : ℕ} [NeZero n] {R : Reader n} {W : Word ↥(space n)}
  {chord : Bool} {j : Fin n} {A : Piece n → Prop}

omit [NeZero n] in
lemma point_line (x : space n) (i : Fin n) (s : ℝ) : point i (s • x) = endpoint x i s := by
  simp [point,endpoint]

lemma moving (R : Reader n) (W : Word ↥(space n)) (chord : Bool) (j : Fin n)
    (a b : ℕ) (x : space n) (s : ℝ) :
    unfolded (stop chord j) (sideWord R W chord j a b) (s • x) =
      sheet chord j (s • x)
        (W.travel (transitions R x) (a,b) s (endpoint x (stop chord j) s)) := by
  rw [travel_eq,moved_endpoint,← iso_move,read,point_line]
  rfl

def motion (hn : 5 ≤ n) (D : Label n A) {R : Reader n} (h : literal R D.word)
    (hstart : ∀ a, 0 < a → (D.leg a).start = D.j)
    (hstop : ∀ a, 0 < a → (D.leg a).finish = stop D.chord D.j)
    (hword : ∀ a, 0 < a → (D.leg a).word = sideWord R D.word D.chord D.j a D.b) :
    D.Motion where
  transitions := transitions R
  frames := compatible (by omega) h
  marked a ha x := by
    filter_upwards with s
    refine ⟨sheet D.chord D.j (s • x),?_,?_⟩
    · rw [hstart a ha,← point_line,sheet_fixes]
    · rw [hstop a ha,hword a ha]
      exact moving _ _ _ _ _ _ _ _

variable {D : Axis.Atlas n} {U : Compression.Target n}

def label (P : Axis.Pictures D A) (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects)
    (hm : Matches chord b U) (hb : 0 < b) (h : literal R W) (hw : Wind chord j W) :
    Label n A :=
  P.label hn hne hR hm hb j W (leg hn hb h hw) hw (fun a _ => fits hn hb h hw a)

def label_motion (P : Axis.Pictures D A) (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects)
    (hm : Matches chord b U) (hb : 0 < b) (h : literal R W) (hw : Wind chord j W) :
    (label P hn hne hR hm hb h hw).Motion :=
  motion hn _ h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem derivative (P : Axis.Pictures D A) (hn : 5 ≤ n) (hne : n ≠ 6) (hR : D.Reflects)
    (hm : Matches chord b U) (hb : 0 < b) (h : literal R W) (hw : Wind chord j W)
    {a : ℕ} (ha : 0 < a) (x : space n) :
    let L := label P hn hne hR hm hb h hw
    HasDerivAt (fun s : ℝ => (leg hn hb h hw a).length (s • x))
      (L.form (L.angleAt a) x) 0 :=
  (label_motion P hn hne hR hm hb h hw).first hn ha x

end Polygon.Transfer.Shear.Path
