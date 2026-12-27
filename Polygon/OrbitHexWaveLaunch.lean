import Polygon.OrbitHexWaveDirections

/-! The matched lengths give exactly the launch rays of the marked
representatives after rotating the start to vertex zero. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Physical Transfer OrbitMark DihedralGroup

lemma Enters.place {p : Leg 6} (h : Enters p) (m : ZMod 6) :
    Enters (Physical.place (r m) p) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  refine ⟨u,v,hu,hv,?_⟩
  have ht (i : Label) : perm (r m) i - 1 = perm (r m) (i-1) := by
    change posIdx m + i - 1 = posIdx m + (i-1)
    abel
  rw [place_out,he]
  change _ = u • side (perm (r m) p.start) + v • back (perm (r m) p.start)
  simp only [side,back,next_r,ht,map_add,map_smul,map_sub,ortho_vertex]

lemma shift_back (a b : ℝ) : ortho (r (5:ZMod 6)) (lat a b) = lat (a+b) (-a) := by
  have ht : lat a b = a • vertex 6 0 + b • vertex 6 1 := by
    rw [v0,v1,lat_smul,lat_smul,lat_add];simp
  rw [ht,map_add,map_smul,map_smul,ortho_vertex,ortho_vertex,
    show perm (r (5:ZMod 6)) 0 = 5 by decide,show perm (r (5:ZMod 6)) 1 = 0 by decide,
    v5,v0,lat_smul,lat_smul,lat_add]
  simp

lemma reflect_back (a b : ℝ) : ortho (sr (4:ZMod 6)) (lat a b) = lat (-a) (a+b) := by
  have ht : lat a b = a • vertex 6 0 + b • vertex 6 1 := by
    rw [v0,v1,lat_smul,lat_smul,lat_add];simp
  rw [ht,map_add,map_smul,map_smul,ortho_vertex,ortho_vertex,
    show perm (sr (4:ZMod 6)) 0 = 2 by decide,show perm (sr (4:ZMod 6)) 1 = 1 by decide,
    v2,v1,lat_smul,lat_smul,lat_add]
  simp

lemma restore_short {b : ℕ} (hb : 0 < b) :
    outgoing (leg01 hb) = ortho (r (5:ZMod 6)) (outgoing (leg12 hb)) := by
  change ray 0 1 (w01 b) = ortho _ (ray 1 2 (w12 b))
  rw [rayO01 hb,rayO12 hb,shift_back]
  congr 1 <;> ring

lemma restore_long {b : ℕ} (hb : 0 < b) (o : Bool) :
    incoming (leg20 hb o) = ortho (sr (4:ZMod 6)) (outgoing (leg20 hb (!o))) := by
  cases o
  · change ray 0 2 (w20 b false).reverse = ortho _ (ray 2 0 (w20 b true))
    rw [rayIalt hb,rayO20 hb,reflect_back]
    congr 1 <;> ring
  · change ray 0 2 (w20 b true).reverse = ortho _ (ray 2 0 (w20 b false))
    rw [rayI20 hb,rayOalt hb,reflect_back]
    congr 1 <;> ring

def Launch (p q : Leg 6) := p.start = q.start ∧ outgoing p = outgoing q

lemma restore {p q : Leg 6} {g h : Physical.Group} (hp : perm g p.start = 0)
    (hq : perm h q.start = 0) (he : ortho g (outgoing p) = ortho h (outgoing q)) :
    Launch p (Physical.place (g⁻¹*h) q) := by
  constructor
  · change p.start = perm _ q.start
    rw [perm_mul,hq,← hp,← perm_mul,inv_mul_cancel,perm_one]
  · rw [place_out,ortho_mul,← he,← ortho_mul,inv_mul_cancel,ortho_one]

lemma restore_pair {p q : Leg 6} {g h : Physical.Group} (hp : perm g p.start = 0)
    (hq : perm h q.start = 0) (he : MirrorImage (ortho h (outgoing q)) (ortho g (outgoing p))) :
    ∃ k : Physical.Group, Launch p (Physical.place k q) := by
  rcases he with he|he
  · exact ⟨_,restore hp hq he⟩
  rw [← ortho_mul] at he
  exact ⟨_,restore hp (by rw [perm_mul,hq];decide) he⟩

set_option maxRecDepth 4096 in
theorem identify_launch (j : Fin 12) (i : Fin 3) {p : Leg 6} (he : Enters p)
    (hl : p.length 0 = segment j i) :
    ∃ (o : Bool) (g : Physical.Group), Launch p (Physical.place g (legs (trials_pos j) o i)) := by
  obtain ⟨m,hm⟩ : ∃ m : ZMod 6, perm (r m) p.start = 0 := by
    exact (show ∀ k : Label, ∃ t : ZMod 6, perm (r t) k = 0 by decide) _
  have hs : (Physical.place (r m) p).start = 0 := hm
  have ht : (Physical.place (r m) p).length 0 = segment j i := by
    have hw := place_length (r m) p 0
    rw [map_zero] at hw
    exact hw.trans hl
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> decide) with rfl|rfl|rfl
  · have h := short_ray hs (he.place m) (by decide : 0 < 17) (prime_samples 0)
      (large_samples 0) ht
    rw [place_out,← ortho_one (n:=6) (outgoing (leg01 (by decide : 0 < 17)))] at h
    refine ⟨true,?_⟩
    exact restore_pair (q := leg01 (by decide : 0 < 17)) (h:=1) hm (by change perm (1:Physical.Group) 0 = 0; decide) h
  · have h := short_ray hs (he.place m) (by decide : 0 < 24) (prime_samples 1)
      (large_samples 1) ht
    rw [place_out,restore_short] at h
    refine ⟨true,?_⟩
    exact restore_pair (q := leg12 (by decide : 0 < 24)) (h:=r 5) hm (by change perm (r (5:ZMod 6)) 1 = 0; decide) h
  · have hp := prime_samples (Concrete.index j)
    have hg := large_samples (Concrete.index j)
    rw [Concrete.index,trial_parameters] at hp hg
    obtain ⟨o,ho⟩ := long_ray hs (he.place m) (trials_pos j) hp hg ht
    rw [place_out,restore_long] at ho
    refine ⟨!o,?_⟩
    exact restore_pair (q := leg20 (trials_pos j) (!o)) (h:=sr 4) hm (by change perm (sr (4:ZMod 6)) 2 = 0; decide) ho

end Polygon.Hexagon.Packet
