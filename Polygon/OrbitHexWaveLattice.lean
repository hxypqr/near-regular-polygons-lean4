import Polygon.OrbitHexWaveIsolation

/-! Vertex colours in the honeycomb survive every side reflection.
At the vertex 0 this gives an explicit integral wedge for a ray. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real OrbitMark Physical Transfer

def Coloured (p : Plane) := ∃ a b : ℤ, p = lat a b ∧ ¬ (3:ℤ) ∣ a-b

lemma vertex_coloured (i : Label) : Coloured (vertex 6 i) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by fin_cases i <;> decide)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,0,by simpa using v0,by decide⟩
  · exact ⟨0,1,by simpa using v1,by decide⟩
  · exact ⟨-1,1,by simpa using v2,by decide⟩
  · exact ⟨-1,0,by simpa using v3,by decide⟩
  · exact ⟨0,-1,by simpa using v4,by decide⟩
  · exact ⟨1,-1,by simpa using v5,by decide⟩

lemma Coloured.reflect {p : Plane} (hp : Coloured p) (i : Label) : Coloured (fire i p) := by
  obtain ⟨a,b,rfl,hn⟩ := hp
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by fin_cases i <;> decide)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1-b,1-a,by rw [f0];push_cast;rfl,by omega⟩
  · exact ⟨a+b-1,2-b,by rw [f1];push_cast;rfl,by omega⟩
  · exact ⟨-2-a,1+a+b,by rw [f2];push_cast;rfl,by omega⟩
  · exact ⟨-1-b,-1-a,by rw [f3];push_cast;rfl,by omega⟩
  · exact ⟨1+a+b,-2-b,by rw [f4];push_cast;rfl,by omega⟩
  · exact ⟨2-a,-1+a+b,by rw [f5];push_cast;rfl,by omega⟩

lemma lat_injective {a b c d : ℝ} (h : lat a b = lat c d) : a = c ∧ b = d := by
  have hz : ‖lat (a-c) (b-d)‖ ^ 2 = 0 := by rw [← lat_sub,h,sub_self,norm_zero]; norm_num
  rw [lat_sq] at hz
  constructor
  · nlinarith [sq_nonneg (a-c+2*(b-d)),sq_nonneg (a-c)]
  · nlinarith [sq_nonneg (2*(a-c)+(b-d)),sq_nonneg (b-d)]

/-- Departure into the open angle, in the actual outgoing direction. -/
def Enters (p : Leg 6) :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ outgoing p = u • side p.start + v • back p.start

def Wedge (x y : ℤ) := x < 0 ∧ x+y < 0 ∧ ¬ (3:ℤ) ∣ 1+x-y

theorem wedge_coordinates {p : Leg 6} (h : p.start = 0) (he : Enters p) :
    ∃ x y : ℤ, outgoing p = lat x y ∧ Wedge x y := by
  have hw (w : Word) : Coloured (run w (vertex 6 p.finish)) := by
    induction w with
    | nil => exact vertex_coloured _
    | cons i w ih => exact ih.reflect _
  obtain ⟨a,b,hh,hc⟩ := hw p.word
  have hx : outgoing p = lat ((a:ℝ)-1) b := by
    rw [outgoing,unfolded_eq,point_zero,hh,h,v0,lat_sub,sub_zero]
  obtain ⟨u,v,hu,hv,he⟩ := he
  rw [hx,h,side,back,show (0:Label)+1 = 1 by decide,show (0:Label)-1 = 5 by decide,
    v1,v0,v5,lat_sub,lat_sub,lat_smul,lat_smul,lat_add] at he
  obtain ⟨h1,h2⟩ := lat_injective he
  exact ⟨a-1,b,by push_cast; exact hx,by exact_mod_cast
      (show (a:ℝ)-1 < 0 by linarith),by exact_mod_cast
      (show (a:ℝ)-1+b < 0 by linarith),by omega⟩

end Polygon.Hexagon.Packet
