module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05286.GridNormalization
public import CslibFrontier.Foundations.Geometry.Orthogonal.Simple

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Orthogonal Macrocell Gadgets for Static Disk Covering NP-Hardness

Constructs the `160 × 160` macrocell variable-loop, literal-wire, and clause-point gadgets on the
bipartite spaced integer grid (`GridNormalization.IsSpacedGridLine`) and establishes their
unit-distance adjacency, mutual isolation, and combinatorial unit-disk forcing lemmas.

Every point lies on an even-parity lattice site (`(x + y) % 2 = 0`), every center lies on an
odd-parity lattice site (`(x + y) % 2 = 1`), and every site lies on a spaced grid line
(`x % 160 ∈ {0, 17, 32, 48, 112, 128, 143}` or `y % 160 ∈ {0, 17, 32, 48, 112, 128, 143}`),
so `GridNormalization.exists_unitDiskCover_le_of_covers` reduces every continuous real disk cover
to a unit-disk subset of no greater squared-radius sum.

## Main definitions

- `rotPoint`, `scaleGrid`, `shiftGrid`: macrocell coordinate transforms at scale `160`.
- `loopStep`, `varLoopPoints`, `varLoopCenters`, `tapIndex`: `256`-step square variable loops
  (`128` points, `128` centers) with `4`-fold rotationally symmetric TRUE/FALSE tap centers.
- `localWireStep`, `wirePoints`, `wireCenters`: literal wires along unit-subdivided orthogonal
  routes (`2 (40 L - 4)` points and `2 (40 L - 4)` centers per wire of Manhattan length `L ≥ 1`).

## Main results

- `varLoop_unitCover_forcing`: every unit-disk cover of a variable loop uses `≥ 64` centers, and
  equality forces either all-TRUE (even-indexed) or all-FALSE (odd-indexed) loop centers.
- `wire_unitCover_forcing`: every unit-disk cover of a wire of parameter `k ≥ 1` uses `≥ k`
  centers, and equality with the clause-covering final center active forces the loop tap center
  to be active.
- `axis_segment_unit_contact`, `box49_axis_contact`, `midpoint_mem_segment_and_not_realPoint`:
  geometric isolation lemmas linking unit-distance contacts on scaled macrocells back to
  continuous contacts in the planar orthogonal drawing.
-/

namespace Papers.arxiv_2603_05286

public section

/-! ### Cardinal directions, 4-fold rotation, and macrocell scaling -/

/-- A cardinal unit step in `ℤ²`: one of `(1, 0)`, `(-1, 0)`, `(0, 1)`, `(0, -1)`. -/
def IsCardinalDir (d : ℤ × ℤ) : Prop :=
  d.1.natAbs + d.2.natAbs = 1

theorem isCardinalDir_iff (d : ℤ × ℤ) :
    IsCardinalDir d ↔ d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) := by
  rcases d with ⟨dx, dy⟩
  unfold IsCardinalDir
  simp only [Prod.mk.injEq]
  constructor
  · intro h; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem isCardinalDir_sub_of_length_eq_one {a b : ℤ × ℤ}
    (h : Cslib.Orthogonal.length a b = 1) :
    IsCardinalDir (b.1 - a.1, b.2 - a.2) := h

/-- Exact 4-fold rotation sending `(1, 0)` to `dir` (complex multiplication by `dir`). -/
@[expose] def rotPoint (dir v : ℤ × ℤ) : ℤ × ℤ :=
  (dir.1 * v.1 - dir.2 * v.2, dir.2 * v.1 + dir.1 * v.2)

/-- Scale a coarse drawing grid point by `160`. -/
@[expose] def scaleGrid (q : ℤ × ℤ) : ℤ × ℤ :=
  (160 * q.1, 160 * q.2)

/-- Translate a local offset `v` into the `160 × 160` macrocell centered at `q`. -/
@[expose] def shiftGrid (q v : ℤ × ℤ) : ℤ × ℤ :=
  (160 * q.1 + v.1, 160 * q.2 + v.2)

theorem rotPoint_fst (dir v : ℤ × ℤ) : (rotPoint dir v).1 = dir.1 * v.1 - dir.2 * v.2 := by
  rfl

theorem rotPoint_snd (dir v : ℤ × ℤ) : (rotPoint dir v).2 = dir.2 * v.1 + dir.1 * v.2 := by
  rfl

theorem scaleGrid_fst (q : ℤ × ℤ) : (scaleGrid q).1 = 160 * q.1 := by
  rfl

theorem scaleGrid_snd (q : ℤ × ℤ) : (scaleGrid q).2 = 160 * q.2 := by
  rfl

theorem shiftGrid_fst (q v : ℤ × ℤ) : (shiftGrid q v).1 = 160 * q.1 + v.1 := by
  rfl

theorem shiftGrid_snd (q v : ℤ × ℤ) : (shiftGrid q v).2 = 160 * q.2 + v.2 := by
  rfl

theorem rotPoint_axis (dir : ℤ × ℤ) (k : ℤ) :
    rotPoint dir (k, 0) = (k * dir.1, k * dir.2) := by
  simp [rotPoint, mul_comm]

theorem rotPoint_length {dir : ℤ × ℤ} (hdir : IsCardinalDir dir) (u v : ℤ × ℤ) :
    Cslib.Orthogonal.length (rotPoint dir u) (rotPoint dir v) =
      Cslib.Orthogonal.length u v := by
  rw [isCardinalDir_iff] at hdir
  rcases hdir with rfl | rfl | rfl | rfl <;>
    simp only [rotPoint, Cslib.Orthogonal.length] <;> omega

theorem rotPoint_parity {dir : ℤ × ℤ} (hdir : IsCardinalDir dir) (v : ℤ × ℤ) :
    ((rotPoint dir v).1 + (rotPoint dir v).2) % 2 = (v.1 + v.2) % 2 := by
  rw [isCardinalDir_iff] at hdir
  rcases hdir with rfl | rfl | rfl | rfl <;> simp only [rotPoint] <;> omega

theorem isSpacedGridLine_neg {x : ℤ} (hx : IsSpacedGridLine x) :
    IsSpacedGridLine (-x) := by
  rw [isSpacedGridLine_iff] at hx ⊢
  omega

theorem isSpacedGridLine_add_mul_160 (q v : ℤ) :
    IsSpacedGridLine (160 * q + v) ↔ IsSpacedGridLine v := by
  rw [isSpacedGridLine_iff, isSpacedGridLine_iff]
  have hmod : (160 * q + v) % 160 = v % 160 := by omega
  rw [hmod]

theorem rotPoint_isSpacedGridLine {dir : ℤ × ℤ} (hdir : IsCardinalDir dir) (v : ℤ × ℤ) :
    (IsSpacedGridLine (rotPoint dir v).1 ∨ IsSpacedGridLine (rotPoint dir v).2) ↔
      (IsSpacedGridLine v.1 ∨ IsSpacedGridLine v.2) := by
  rw [isCardinalDir_iff] at hdir
  rcases hdir with rfl | rfl | rfl | rfl
  · simp [rotPoint]
  · have h1 : rotPoint (-1, 0) v = (-v.1, -v.2) := by simp [rotPoint]
    rw [h1]
    constructor <;> rintro (h | h)
    · exact Or.inl (by simpa using isSpacedGridLine_neg h)
    · exact Or.inr (by simpa using isSpacedGridLine_neg h)
    · exact Or.inl (isSpacedGridLine_neg h)
    · exact Or.inr (isSpacedGridLine_neg h)
  · have h1 : rotPoint (0, 1) v = (-v.2, v.1) := by simp [rotPoint]
    rw [h1]
    constructor <;> rintro (h | h)
    · exact Or.inr (by simpa using isSpacedGridLine_neg h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl (isSpacedGridLine_neg h)
  · have h1 : rotPoint (0, -1) v = (v.2, -v.1) := by simp [rotPoint]
    rw [h1]
    constructor <;> rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by simpa using isSpacedGridLine_neg h)
    · exact Or.inr (isSpacedGridLine_neg h)
    · exact Or.inl h

theorem shiftGrid_parity (q v : ℤ × ℤ) :
    ((shiftGrid q v).1 + (shiftGrid q v).2) % 2 = (v.1 + v.2) % 2 := by
  simp only [shiftGrid]
  omega

theorem shiftGrid_isSpacedGridLine (q v : ℤ × ℤ) :
    (IsSpacedGridLine (shiftGrid q v).1 ∨ IsSpacedGridLine (shiftGrid q v).2) ↔
      (IsSpacedGridLine v.1 ∨ IsSpacedGridLine v.2) := by
  simp only [shiftGrid, isSpacedGridLine_add_mul_160]

theorem shiftGrid_length (q u v : ℤ × ℤ) :
    Cslib.Orthogonal.length (shiftGrid q u) (shiftGrid q v) =
      Cslib.Orthogonal.length u v := by
  simp only [shiftGrid, Cslib.Orthogonal.length]
  omega

theorem norm_gridToPoint2_sub_eq_one_iff_length (a b : ℤ × ℤ) :
    ‖gridToPoint2 a - gridToPoint2 b‖ = 1 ↔ Cslib.Orthogonal.length a b = 1 := by
  rw [norm_gridToPoint2_sub_eq_one_iff]
  unfold Cslib.Orthogonal.length
  constructor
  · intro h
    have hab1 : (a.1 - b.1).natAbs ^ 2 + (a.2 - b.2).natAbs ^ 2 = 1 := by
      zify
      simpa only [sq_abs] using h
    have h1 : (b.1 - a.1).natAbs = (a.1 - b.1).natAbs := by omega
    have h2 : (b.2 - a.2).natAbs = (a.2 - b.2).natAbs := by omega
    rw [h1, h2]
    have hx : (a.1 - b.1).natAbs ≤ 1 := by nlinarith
    have hy : (a.2 - b.2).natAbs ≤ 1 := by nlinarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with hxa | hxa <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy with hya | hya <;>
      simp_all
  · intro h
    have hcases : (b.1 - a.1 = 1 ∧ b.2 - a.2 = 0) ∨ (b.1 - a.1 = -1 ∧ b.2 - a.2 = 0) ∨
        (b.1 - a.1 = 0 ∧ b.2 - a.2 = 1) ∨ (b.1 - a.1 = 0 ∧ b.2 - a.2 = -1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

/-! ### Variable loop gadget (`256` steps on `[-32, 32]²`) -/

/-- The `k`-th step (`0 ≤ k < 256`) counterclockwise around the `[-32, 32]²` square loop,
starting at `(32, 0)`. Even indices are loop points; odd indices are loop centers. -/
@[expose] def loopStep (k : ℕ) : ℤ × ℤ :=
  if k < 32 then (32, (k : ℤ))
  else if k < 96 then (64 - (k : ℤ), 32)
  else if k < 160 then (-32, 128 - (k : ℤ))
  else if k < 224 then ((k : ℤ) - 192, -32)
  else (32, (k : ℤ) - 256)

/-- The `128` even-parity points of the variable loop centered at `q`. -/
def varLoopPoints (q : ℤ × ℤ) : List (ℤ × ℤ) :=
  (List.range 128).map fun r => shiftGrid q (loopStep (2 * r))

/-- The `128` odd-parity centers of the variable loop centered at `q`. Even indices `r`
correspond to the `64` TRUE centers; odd indices `r` correspond to the `64` FALSE centers. -/
def varLoopCenters (q : ℤ × ℤ) : List (ℤ × ℤ) :=
  (List.range 128).map fun r => shiftGrid q (loopStep (2 * r + 1))

/-- Local East-exit tap center on the variable loop for literal polarity `pol`. -/
def tapOffsetPoint (pol : Bool) : ℤ × ℤ :=
  (32, if pol then 17 else -17)

/-- Index in `0..127` of the loop center matching `rotPoint dir (tapOffsetPoint pol)`.
Even for `pol = true` (TRUE center), odd for `pol = false` (FALSE center). -/
def tapIndex (dir : ℤ × ℤ) (pol : Bool) : ℕ :=
  if dir = (1, 0) then (if pol then 8 else 119)
  else if dir = (0, 1) then (if pol then 40 else 23)
  else if dir = (-1, 0) then (if pol then 72 else 55)
  else (if pol then 104 else 87)

theorem tapIndex_spec {dir : ℤ × ℤ} (hdir : IsCardinalDir dir) (pol : Bool) :
    tapIndex dir pol < 128 ∧
    tapIndex dir pol % 2 = (if pol then 0 else 1) ∧
    loopStep (2 * tapIndex dir pol + 1) = rotPoint dir (tapOffsetPoint pol) := by
  rw [isCardinalDir_iff] at hdir
  rcases hdir with rfl | rfl | rfl | rfl <;> cases pol <;> decide

theorem loopStep_linf {k : ℕ} (hk : k < 256) :
    max (loopStep k).1.natAbs (loopStep k).2.natAbs = 32 := by
  unfold loopStep
  split_ifs <;> omega

theorem loopStep_bounds {k : ℕ} (hk : k < 256) :
    -32 ≤ (loopStep k).1 ∧ (loopStep k).1 ≤ 32 ∧
    -32 ≤ (loopStep k).2 ∧ (loopStep k).2 ≤ 32 := by
  unfold loopStep
  split_ifs <;> omega

theorem loopStep_parity (k : ℕ) :
    ((loopStep k).1 + (loopStep k).2) % 2 = ((k : ℤ) % 2) := by
  unfold loopStep
  split_ifs <;> omega

theorem loopStep_isSpacedGridLine (k : ℕ) :
    IsSpacedGridLine (loopStep k).1 ∨ IsSpacedGridLine (loopStep k).2 := by
  rw [isSpacedGridLine_iff, isSpacedGridLine_iff]
  unfold loopStep
  split_ifs <;> omega

theorem loopStep_adj_succ {k : ℕ} (hk : k < 256) :
    Cslib.Orthogonal.length (loopStep k) (loopStep ((k + 1) % 256)) = 1 := by
  unfold loopStep Cslib.Orthogonal.length
  split_ifs <;> omega

theorem loopStep_unit_adj_iff {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    Cslib.Orthogonal.length (loopStep a) (loopStep b) = 1 ↔
      b = (a + 1) % 256 ∨ a = (b + 1) % 256 := by
  constructor
  · intro h
    unfold loopStep Cslib.Orthogonal.length at h
    split_ifs at h <;> omega
  · rintro (rfl | rfl)
    · exact loopStep_adj_succ ha
    · have h := loopStep_adj_succ hb
      unfold Cslib.Orthogonal.length at h ⊢
      omega

theorem loopStep_injective {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (h : loopStep a = loopStep b) : a = b := by
  unfold loopStep at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem varLoopPoints_length (q : ℤ × ℤ) : (varLoopPoints q).length = 128 := by
  simp [varLoopPoints]

theorem varLoopCenters_length (q : ℤ × ℤ) : (varLoopCenters q).length = 128 := by
  simp [varLoopCenters]

theorem varLoopPoints_getElem (q : ℤ × ℤ) (r : ℕ) (hr : r < 128) :
    (varLoopPoints q)[r]'(by rw [varLoopPoints_length]; exact hr) =
      shiftGrid q (loopStep (2 * r)) := by
  simp only [varLoopPoints, List.getElem_map, List.getElem_range]

theorem varLoopCenters_getElem (q : ℤ × ℤ) (r : ℕ) (hr : r < 128) :
    (varLoopCenters q)[r]'(by rw [varLoopCenters_length]; exact hr) =
      shiftGrid q (loopStep (2 * r + 1)) := by
  simp only [varLoopCenters, List.getElem_map, List.getElem_range]

theorem varLoopPoints_mem_props {q p : ℤ × ℤ} (hp : p ∈ varLoopPoints q) :
    (p.1 + p.2) % 2 = 0 ∧ (IsSpacedGridLine p.1 ∨ IsSpacedGridLine p.2) ∧
    (p.1 - 160 * q.1).natAbs ≤ 32 ∧ (p.2 - 160 * q.2).natAbs ≤ 32 := by
  simp only [varLoopPoints, List.mem_map, List.mem_range] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have h2r : 2 * r < 256 := by omega
  have hpar := loopStep_parity (2 * r)
  have hsp := loopStep_isSpacedGridLine (2 * r)
  have hb := loopStep_bounds h2r
  refine ⟨?_, (shiftGrid_isSpacedGridLine q _).mpr hsp, ?_, ?_⟩
  · rw [shiftGrid_parity, hpar]; omega
  · simp only [shiftGrid]; omega
  · simp only [shiftGrid]; omega

theorem varLoopCenters_mem_props {q c : ℤ × ℤ} (hc : c ∈ varLoopCenters q) :
    (c.1 + c.2) % 2 = 1 ∧ (IsSpacedGridLine c.1 ∨ IsSpacedGridLine c.2) ∧
    (c.1 - 160 * q.1).natAbs ≤ 32 ∧ (c.2 - 160 * q.2).natAbs ≤ 32 := by
  simp only [varLoopCenters, List.mem_map, List.mem_range] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  have h2r : 2 * r + 1 < 256 := by omega
  have hpar := loopStep_parity (2 * r + 1)
  have hsp := loopStep_isSpacedGridLine (2 * r + 1)
  have hb := loopStep_bounds h2r
  refine ⟨?_, (shiftGrid_isSpacedGridLine q _).mpr hsp, ?_, ?_⟩
  · rw [shiftGrid_parity, hpar]; omega
  · simp only [shiftGrid]; omega
  · simp only [shiftGrid]; omega

/-! ### Local tap-to-axis path and full literal wire gadget -/

/-- The `t`-th step (`0 ≤ t < 144`) of the local East-exit tap-to-axis path inside macrocell `q₀`,
starting at `(33, ±17)` adjacent to `tapOffsetPoint pol = (32, ±17)` and ending at `(159, 0)`
adjacent to `(160, 0) = 160 • (q₁ - q₀)`. -/
@[expose] def localWireStep (pol : Bool) (t : ℕ) : ℤ × ℤ :=
  if t < 16 then (33 + (t : ℤ), if pol then 17 else -17)
  else if t < 33 then (48, if pol then 32 - (t : ℤ) else (t : ℤ) - 32)
  else (16 + (t : ℤ), 0)

theorem localWireStep_zero (pol : Bool) :
    localWireStep pol 0 = (33, if pol then 17 else -17) := by
  cases pol <;> rfl

theorem localWireStep_143 (pol : Bool) :
    localWireStep pol 143 = (159, 0) := by
  cases pol <;> rfl

theorem localWireStep_parity (pol : Bool) (t : ℕ) :
    ((localWireStep pol t).1 + (localWireStep pol t).2) % 2 = ((t : ℤ) % 2) := by
  cases pol <;> unfold localWireStep <;> split_ifs <;> omega

theorem localWireStep_isSpacedGridLine (pol : Bool) (t : ℕ) :
    IsSpacedGridLine (localWireStep pol t).1 ∨ IsSpacedGridLine (localWireStep pol t).2 := by
  rw [isSpacedGridLine_iff, isSpacedGridLine_iff]
  cases pol <;> unfold localWireStep <;> split_ifs <;> omega

theorem localWireStep_bounds (pol : Bool) {t : ℕ} (ht : t < 144) :
    33 ≤ (localWireStep pol t).1 ∧ (localWireStep pol t).1 ≤ 159 ∧
    -17 ≤ (localWireStep pol t).2 ∧ (localWireStep pol t).2 ≤ 17 := by
  cases pol <;> unfold localWireStep <;> split_ifs <;> omega

theorem localWireStep_lt_33_bounds (pol : Bool) {t : ℕ} (ht : t < 33) :
    33 ≤ (localWireStep pol t).1 ∧ (localWireStep pol t).1 ≤ 48 ∧
    -17 ≤ (localWireStep pol t).2 ∧ (localWireStep pol t).2 ≤ 17 := by
  cases pol <;> unfold localWireStep <;> split_ifs <;> omega

theorem localWireStep_ge_33 (pol : Bool) {t : ℕ} (ht : 33 ≤ t) :
    localWireStep pol t = (((16 + t : ℕ) : ℤ), 0) := by
  unfold localWireStep
  split_ifs <;> try omega
  ext
  · push_cast; ring
  · rfl

theorem localWireStep_adj_succ (pol : Bool) {t : ℕ} (ht : t + 1 < 144) :
    Cslib.Orthogonal.length (localWireStep pol t) (localWireStep pol (t + 1)) = 1 := by
  cases pol <;> unfold localWireStep Cslib.Orthogonal.length <;> split_ifs <;> omega

theorem localWireStep_unit_adj_iff (pol : Bool) {a b : ℕ} (ha : a < 144) (hb : b < 144) :
    Cslib.Orthogonal.length (localWireStep pol a) (localWireStep pol b) = 1 ↔
      b = a + 1 ∨ a = b + 1 := by
  constructor
  · intro h
    cases pol <;> unfold localWireStep Cslib.Orthogonal.length at h <;> split_ifs at h <;> omega
  · rintro (rfl | rfl)
    · exact localWireStep_adj_succ pol hb
    · have h := localWireStep_adj_succ pol ha
      unfold Cslib.Orthogonal.length at h ⊢
      omega

theorem localWireStep_tap_contact (pol : Bool) {t : ℕ} (ht : t < 144) {k : ℕ} (hk : k < 256)
    {dir : ℤ × ℤ} (hdir : IsCardinalDir dir) :
    Cslib.Orthogonal.length (rotPoint dir (localWireStep pol t)) (loopStep k) = 1 ↔
      t = 0 ∧ k = 2 * tapIndex dir pol + 1 := by
  have htap := tapIndex_spec hdir pol
  constructor
  · intro hlen
    have hdir_inv : IsCardinalDir (dir.1, -dir.2) := by
      rw [isCardinalDir_iff] at hdir ⊢
      rcases hdir with rfl | rfl | rfl | rfl <;> simp
    have hrot_inv : ∀ v : ℤ × ℤ, rotPoint (dir.1, -dir.2) (rotPoint dir v) = v := by
      intro v
      rw [isCardinalDir_iff] at hdir
      rcases hdir with rfl | rfl | rfl | rfl <;> simp [rotPoint]
    have hlen' : Cslib.Orthogonal.length (localWireStep pol t)
        (rotPoint (dir.1, -dir.2) (loopStep k)) = 1 := by
      rw [← hrot_inv (localWireStep pol t)]
      exact (rotPoint_length hdir_inv _ _).trans hlen
    have hlb := loopStep_bounds hk
    have hw_bounds : -32 ≤ (rotPoint (dir.1, -dir.2) (loopStep k)).1 ∧
        (rotPoint (dir.1, -dir.2) (loopStep k)).1 ≤ 32 := by
      rw [isCardinalDir_iff] at hdir
      rcases hdir with rfl | rfl | rfl | rfl <;> simp only [rotPoint] <;> omega
    have hvb := localWireStep_bounds pol ht
    have hv1 : (localWireStep pol t).1 = 33 := by
      unfold Cslib.Orthogonal.length at hlen'
      omega
    have ht0 : t = 0 := by
      cases pol <;> unfold localWireStep at hv1 <;> split_ifs at hv1 <;> omega
    subst ht0
    rw [localWireStep_zero] at hlen'
    have hw_eq : rotPoint (dir.1, -dir.2) (loopStep k) = tapOffsetPoint pol := by
      unfold Cslib.Orthogonal.length at hlen'
      unfold tapOffsetPoint
      cases pol <;> ext <;> omega
    have hlk : loopStep k = rotPoint dir (tapOffsetPoint pol) := by
      rw [← hw_eq]
      rw [isCardinalDir_iff] at hdir
      rcases hdir with rfl | rfl | rfl | rfl <;> simp [rotPoint]
    have hk_eq : k = 2 * tapIndex dir pol + 1 :=
      loopStep_injective hk (by omega) (hlk.trans htap.2.2.symm)
    exact ⟨rfl, hk_eq⟩
  · rintro ⟨rfl, rfl⟩
    rw [localWireStep_zero, htap.2.2, rotPoint_length hdir]
    cases pol <;> decide

theorem localWireStep_diff_dir_disjoint (pol₁ pol₂ : Bool) {t₁ t₂ : ℕ}
    (ht₁ : t₁ < 144) (ht₂ : t₂ < 144) {dir₁ dir₂ : ℤ × ℤ}
    (hd₁ : IsCardinalDir dir₁) (hd₂ : IsCardinalDir dir₂) (hne : dir₁ ≠ dir₂) :
    1 < Cslib.Orthogonal.length (rotPoint dir₁ (localWireStep pol₁ t₁))
      (rotPoint dir₂ (localWireStep pol₂ t₂)) := by
  have hb₁ := localWireStep_bounds pol₁ ht₁
  have hb₂ := localWireStep_bounds pol₂ ht₂
  rw [isCardinalDir_iff] at hd₁ hd₂
  rcases hd₁ with rfl | rfl | rfl | rfl <;>
    rcases hd₂ with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | (simp only [rotPoint, Cslib.Orthogonal.length]; omega)

/-- The `4 * (40 * L - 4)` vertices of a literal wire along a unit-subdivided route `unitRoute`
(with `unitRoute.length = L + 1 ≥ 2`, starting at variable vertex `q₀` and ending at clause
vertex `q_L`). Even positions are wire points; odd positions are wire centers. -/
def wireVertices (pol : Bool) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | q₀ :: q₁ :: rest =>
    let dir := (q₁.1 - q₀.1, q₁.2 - q₀.2)
    let pref := (List.range 144).map fun t => shiftGrid q₀ (rotPoint dir (localWireStep pol t))
    let tailSegs := (q₁ :: rest).consecutivePairs.flatMap fun e =>
      (List.range 160).map fun (k : ℕ) =>
        (160 * e.1.1 + (k : ℤ) * (e.2.1 - e.1.1), 160 * e.1.2 + (k : ℤ) * (e.2.2 - e.1.2))
    pref ++ tailSegs
  | _ => []

/-- The `2 * (40 * L - 4)` even-parity wire points along `unitRoute`. -/
def wirePoints (pol : Bool) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | q₀ :: q₁ :: rest =>
    let dir := (q₁.1 - q₀.1, q₁.2 - q₀.2)
    let pref := (List.range 72).map fun r =>
      shiftGrid q₀ (rotPoint dir (localWireStep pol (2 * r)))
    let tailSegs := (q₁ :: rest).consecutivePairs.flatMap fun e =>
      (List.range 80).map fun r =>
        (160 * e.1.1 + ((2 * r : ℕ) : ℤ) * (e.2.1 - e.1.1),
         160 * e.1.2 + ((2 * r : ℕ) : ℤ) * (e.2.2 - e.1.2))
    pref ++ tailSegs
  | _ => []

/-- The `2 * (40 * L - 4)` odd-parity wire centers along `unitRoute`. -/
def wireCenters (pol : Bool) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | q₀ :: q₁ :: rest =>
    let dir := (q₁.1 - q₀.1, q₁.2 - q₀.2)
    let pref := (List.range 72).map fun r =>
      shiftGrid q₀ (rotPoint dir (localWireStep pol (2 * r + 1)))
    let tailSegs := (q₁ :: rest).consecutivePairs.flatMap fun e =>
      (List.range 80).map fun r =>
        (160 * e.1.1 + ((2 * r + 1 : ℕ) : ℤ) * (e.2.1 - e.1.1),
         160 * e.1.2 + ((2 * r + 1 : ℕ) : ℤ) * (e.2.2 - e.1.2))
    pref ++ tailSegs
  | _ => []

@[simp] theorem wirePoints_nil (pol : Bool) : wirePoints pol [] = [] := by rfl
@[simp] theorem wirePoints_singleton (pol : Bool) (q : ℤ × ℤ) : wirePoints pol [q] = [] := by rfl
@[simp] theorem wireCenters_nil (pol : Bool) : wireCenters pol [] = [] := by rfl
@[simp] theorem wireCenters_singleton (pol : Bool) (q : ℤ × ℤ) : wireCenters pol [q] = [] := by rfl

theorem wirePoints_cons_cons (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ)) :
    wirePoints pol (q₀ :: q₁ :: rest) =
      ((List.range 72).map fun r =>
        shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2) (localWireStep pol (2 * r)))) ++
      ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 80).map fun r =>
          (160 * e.1.1 + ((2 * r : ℕ) : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + ((2 * r : ℕ) : ℤ) * (e.2.2 - e.1.2))) := by rfl

theorem wireCenters_cons_cons (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ)) :
    wireCenters pol (q₀ :: q₁ :: rest) =
      ((List.range 72).map fun r =>
        shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2) (localWireStep pol (2 * r + 1)))) ++
      ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 80).map fun r =>
          (160 * e.1.1 + ((2 * r + 1 : ℕ) : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + ((2 * r + 1 : ℕ) : ℤ) * (e.2.2 - e.1.2))) := by rfl

private lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih fun x hx => hf x (List.mem_cons_of_mem a hx)]
    ring

private lemma length_consecutivePairs_cons {α : Type*} (a : α) (rest : List α) :
    (a :: rest).consecutivePairs.length = rest.length := by
  simp [List.consecutivePairs]

theorem wireVertices_length (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ)) :
    (wireVertices pol (q₀ :: q₁ :: rest)).length = 144 + 160 * rest.length := by
  simp only [wireVertices, List.length_append, List.length_map, List.length_range]
  rw [length_flatMap_const _ _ 160 (by intro e _; simp), length_consecutivePairs_cons]
  ring

theorem wirePoints_length (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ)) :
    (wirePoints pol (q₀ :: q₁ :: rest)).length = 72 + 80 * rest.length := by
  simp only [wirePoints, List.length_append, List.length_map, List.length_range]
  rw [length_flatMap_const _ _ 80 (by intro e _; simp), length_consecutivePairs_cons]
  ring

theorem wireCenters_length (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ)) :
    (wireCenters pol (q₀ :: q₁ :: rest)).length = 72 + 80 * rest.length := by
  simp only [wireCenters, List.length_append, List.length_map, List.length_range]
  rw [length_flatMap_const _ _ 80 (by intro e _; simp), length_consecutivePairs_cons]
  ring

private lemma getElem_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hc : 0 < c) (hf : ∀ a ∈ l, (f a).length = c) (idx : ℕ)
    (hidx : idx < (l.flatMap f).length) :
    have hdiv : idx / c < l.length := by
      have hlen := length_flatMap_const l f c hf
      rw [hlen] at hidx
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hmod : idx % c < (f (l[idx / c]'hdiv)).length := by
      rw [hf _ (List.getElem_mem _)]
      exact Nat.mod_lt _ hc
    (l.flatMap f)[idx]'hidx = (f (l[idx / c]'hdiv))[idx % c]'hmod := by
  intro hdiv hmod
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    have hfa : (f a).length = c := hf a (by simp)
    have hcons : ((a :: t).flatMap f)[idx]'hidx = (f a ++ t.flatMap f)[idx]'hidx := rfl
    rw [hcons]
    by_cases hlt : idx < c
    · have hd0 : idx / c = 0 := Nat.div_eq_of_lt hlt
      have hm0 : idx % c = idx := Nat.mod_eq_of_lt hlt
      rw [List.getElem_append_left (by omega)]
      simp [hd0, hm0]
    · push Not at hlt
      rw [List.getElem_append_right (by omega)]
      have hlen' : idx - c < (t.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, hfa] at hidx
        omega
      have hih := ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) (idx - c) hlen'
      have hsub : idx - (f a).length = idx - c := by omega
      have h1 : 1 ≤ idx / c := Nat.div_pos hlt hc
      have hmul : c * (idx / c) = c * (idx / c - 1) + c := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
      have hdivmod := Nat.div_add_mod idx c
      have h2 : idx - c = c * (idx / c - 1) + idx % c := by omega
      have hdiv_succ : idx / c = (idx - c) / c + 1 := by
        have h3 : (idx - c) / c = idx / c - 1 := by
          rw [h2, Nat.mul_add_div hc, Nat.div_eq_of_lt (Nat.mod_lt idx hc), add_zero]
        omega
      have hmod_eq : (idx - c) % c = idx % c := by
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt idx hc)]
      have hstep : (t.flatMap f)[idx - (f a).length]'(by omega) = (t.flatMap f)[idx - c]'hlen' := by
        simp only [hsub]
      rw [hstep, hih]
      simp only [hdiv_succ, hmod_eq, List.getElem_cons_succ]

private lemma getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(h ▸ hi) := by
  subst h; rfl

/-- Direct formula for `wireVertices` at index `idx < 144`. -/
theorem wireVertices_getElem_lt (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ))
    (idx : ℕ) (hidx : idx < 144) :
    (wireVertices pol (q₀ :: q₁ :: rest))[idx]'(by rw [wireVertices_length]; omega) =
      shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2) (localWireStep pol idx)) := by
  have heq : wireVertices pol (q₀ :: q₁ :: rest) =
      ((List.range 144).map fun t =>
        shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2) (localWireStep pol t))) ++
      ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 160).map fun (k : ℕ) =>
          (160 * e.1.1 + (k : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + (k : ℤ) * (e.2.2 - e.1.2))) := rfl
  rw [getElem_congr_list heq, List.getElem_append_left (by simp [hidx])]
  simp

/-- Direct formula for `wireVertices` at index `144 ≤ idx < 144 + 160 * rest.length`. -/
theorem wireVertices_getElem_ge (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ))
    (idx : ℕ) (hge : 144 ≤ idx) (hlt : idx < 144 + 160 * rest.length) :
    let e := (q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
      rw [length_consecutivePairs_cons]; omega)
    let k := (idx - 144) % 160
    (wireVertices pol (q₀ :: q₁ :: rest))[idx]'(by rw [wireVertices_length]; exact hlt) =
      (160 * e.1.1 + (k : ℤ) * (e.2.1 - e.1.1), 160 * e.1.2 + (k : ℤ) * (e.2.2 - e.1.2)) := by
  have heq : wireVertices pol (q₀ :: q₁ :: rest) =
      ((List.range 144).map fun t =>
        shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2) (localWireStep pol t))) ++
      ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 160).map fun (k : ℕ) =>
          (160 * e.1.1 + (k : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + (k : ℤ) * (e.2.2 - e.1.2))) := rfl
  have hsub : idx - 144 < ((q₁ :: rest).consecutivePairs.flatMap fun e =>
      (List.range 160).map fun (k : ℕ) =>
        (160 * e.1.1 + (k : ℤ) * (e.2.1 - e.1.1),
         160 * e.1.2 + (k : ℤ) * (e.2.2 - e.1.2))).length := by
    rw [length_flatMap_const _ _ 160 (by intro e _; simp only [List.length_map, List.length_range]),
      length_consecutivePairs_cons]
    omega
  dsimp only
  rw [getElem_congr_list heq,
    List.getElem_append_right (by simp only [List.length_map, List.length_range]; exact hge)]
  simp only [List.length_map, List.length_range]
  rw [getElem_flatMap_const _ _ 160 (by omega)
    (by intro e _; simp only [List.length_map, List.length_range]) (idx - 144) hsub]
  simp only [List.getElem_map, List.getElem_range]

theorem wirePoints_getElem_eq (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ))
    (r : ℕ) (hr : r < 72 + 80 * rest.length) :
    (wirePoints pol (q₀ :: q₁ :: rest))[r]'(by rw [wirePoints_length]; exact hr) =
      (wireVertices pol (q₀ :: q₁ :: rest))[2 * r]'(by rw [wireVertices_length]; omega) := by
  have heq : wirePoints pol (q₀ :: q₁ :: rest) =
      ((List.range 72).map fun r =>
        shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2) (localWireStep pol (2 * r)))) ++
      ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 80).map fun r =>
          (160 * e.1.1 + ((2 * r : ℕ) : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + ((2 * r : ℕ) : ℤ) * (e.2.2 - e.1.2))) := rfl
  by_cases h72 : r < 72
  · rw [wireVertices_getElem_lt pol q₀ q₁ rest (2 * r) (by omega),
      getElem_congr_list heq,
      List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact h72)]
    simp only [List.getElem_map, List.getElem_range]
  · push Not at h72
    rw [wireVertices_getElem_ge pol q₀ q₁ rest (2 * r) (by omega) (by omega),
      getElem_congr_list heq,
      List.getElem_append_right (by simp only [List.length_map, List.length_range]; exact h72)]
    have hsub : r - 72 < ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 80).map fun r =>
          (160 * e.1.1 + ((2 * r : ℕ) : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + ((2 * r : ℕ) : ℤ) * (e.2.2 - e.1.2))).length := by
      rw [length_flatMap_const _ _ 80
        (by intro e _; simp only [List.length_map, List.length_range]),
        length_consecutivePairs_cons]
      omega
    simp only [List.length_map, List.length_range]
    rw [getElem_flatMap_const _ _ 80 (by omega)
      (by intro e _; simp only [List.length_map, List.length_range]) (r - 72) hsub]
    have hdiv : (2 * r - 144) / 160 = (r - 72) / 80 := by omega
    have hmod : (2 * r - 144) % 160 = 2 * ((r - 72) % 80) := by omega
    simp only [List.getElem_map, List.getElem_range, hdiv, hmod]

theorem wireCenters_getElem_eq (pol : Bool) (q₀ q₁ : ℤ × ℤ) (rest : List (ℤ × ℤ))
    (r : ℕ) (hr : r < 72 + 80 * rest.length) :
    (wireCenters pol (q₀ :: q₁ :: rest))[r]'(by rw [wireCenters_length]; exact hr) =
      (wireVertices pol (q₀ :: q₁ :: rest))[2 * r + 1]'(by rw [wireVertices_length]; omega) := by
  have heq : wireCenters pol (q₀ :: q₁ :: rest) =
      ((List.range 72).map fun r =>
        shiftGrid q₀ (rotPoint (q₁.1 - q₀.1, q₁.2 - q₀.2)
          (localWireStep pol (2 * r + 1)))) ++
      ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 80).map fun r =>
          (160 * e.1.1 + ((2 * r + 1 : ℕ) : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + ((2 * r + 1 : ℕ) : ℤ) * (e.2.2 - e.1.2))) := rfl
  by_cases h72 : r < 72
  · rw [wireVertices_getElem_lt pol q₀ q₁ rest (2 * r + 1) (by omega),
      getElem_congr_list heq,
      List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact h72)]
    simp only [List.getElem_map, List.getElem_range]
  · push Not at h72
    rw [wireVertices_getElem_ge pol q₀ q₁ rest (2 * r + 1) (by omega) (by omega),
      getElem_congr_list heq,
      List.getElem_append_right (by simp only [List.length_map, List.length_range]; exact h72)]
    have hsub : r - 72 < ((q₁ :: rest).consecutivePairs.flatMap fun e =>
        (List.range 80).map fun r =>
          (160 * e.1.1 + ((2 * r + 1 : ℕ) : ℤ) * (e.2.1 - e.1.1),
           160 * e.1.2 + ((2 * r + 1 : ℕ) : ℤ) * (e.2.2 - e.1.2))).length := by
      rw [length_flatMap_const _ _ 80
        (by intro e _; simp only [List.length_map, List.length_range]),
        length_consecutivePairs_cons]
      omega
    simp only [List.length_map, List.length_range]
    rw [getElem_flatMap_const _ _ 80 (by omega)
      (by intro e _; simp only [List.length_map, List.length_range]) (r - 72) hsub]
    have hdiv : (2 * r + 1 - 144) / 160 = (r - 72) / 80 := by omega
    have hmod : (2 * r + 1 - 144) % 160 = 2 * ((r - 72) % 80) + 1 := by omega
    simp only [List.getElem_map, List.getElem_range, hdiv, hmod]

/-- Every vertex of `wireVertices pol (q₀ :: q₁ :: rest)` has parity matching its index and
lies on a spaced grid line (whenever `q₀ :: q₁ :: rest` is unit-step). -/
theorem wireVertices_getElem_props (pol : Bool) {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)}
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, Cslib.Orthogonal.length e.1 e.2 = 1)
    (idx : ℕ) (hidx : idx < 144 + 160 * rest.length) :
    let v := (wireVertices pol (q₀ :: q₁ :: rest))[idx]'(by rw [wireVertices_length]; exact hidx)
    ((v.1 + v.2) % 2 = ((idx : ℤ) % 2)) ∧ (IsSpacedGridLine v.1 ∨ IsSpacedGridLine v.2) := by
  have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
    hunit (q₀, q₁) (by simp [List.consecutivePairs])
  dsimp only
  by_cases h144 : idx < 144
  · rw [wireVertices_getElem_lt pol q₀ q₁ rest idx h144]
    refine ⟨?_, ?_⟩
    · rw [shiftGrid_parity, rotPoint_parity hd0, localWireStep_parity pol idx]
    · rw [shiftGrid_isSpacedGridLine, rotPoint_isSpacedGridLine hd0]
      exact localWireStep_isSpacedGridLine pol idx
  · push Not at h144
    rw [wireVertices_getElem_ge pol q₀ q₁ rest idx h144 hidx]
    set e := (q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
      rw [length_consecutivePairs_cons]; omega)
    have hde : IsCardinalDir (e.2.1 - e.1.1, e.2.2 - e.1.2) :=
      hunit e (List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem _))
    rw [isCardinalDir_iff] at hde
    refine ⟨?_, ?_⟩
    · rcases hde with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
    · rw [isSpacedGridLine_iff, isSpacedGridLine_iff]
      rcases hde with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega

theorem wirePoints_mem_props (pol : Bool) {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)}
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, Cslib.Orthogonal.length e.1 e.2 = 1)
    {p : ℤ × ℤ} (hp : p ∈ wirePoints pol (q₀ :: q₁ :: rest)) :
    (p.1 + p.2) % 2 = 0 ∧ (IsSpacedGridLine p.1 ∨ IsSpacedGridLine p.2) := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  rw [wirePoints_length] at hr
  rw [wirePoints_getElem_eq pol q₀ q₁ rest r hr]
  have h := wireVertices_getElem_props pol hunit (2 * r) (by omega)
  exact ⟨by dsimp only at h; omega, h.2⟩

theorem wireCenters_mem_props (pol : Bool) {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)}
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, Cslib.Orthogonal.length e.1 e.2 = 1)
    {c : ℤ × ℤ} (hc : c ∈ wireCenters pol (q₀ :: q₁ :: rest)) :
    (c.1 + c.2) % 2 = 1 ∧ (IsSpacedGridLine c.1 ∨ IsSpacedGridLine c.2) := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
  rw [wireCenters_length] at hr
  rw [wireCenters_getElem_eq pol q₀ q₁ rest r hr]
  have h := wireVertices_getElem_props pol hunit (2 * r + 1) (by omega)
  exact ⟨by dsimp only at h; omega, h.2⟩

private lemma consecutivePairs_getElem_eq {α : Type*} (l : List α) (s : ℕ)
    (hs : s < l.consecutivePairs.length) :
    have hs0 : s < l.length := by
      cases l with
      | nil => simp [List.consecutivePairs] at hs
      | cons a t => simp [List.consecutivePairs] at hs; simp; omega
    have hs1 : s + 1 < l.length := by
      cases l with
      | nil => simp [List.consecutivePairs] at hs
      | cons a t => simp [List.consecutivePairs] at hs; simp; omega
    l.consecutivePairs[s]'hs = (l[s]'hs0, l[s + 1]'hs1) := by
  intro hs0 hs1
  cases l with
  | nil => simp [List.consecutivePairs] at hs
  | cons a t =>
    simp [List.consecutivePairs]

/-- Consecutive vertices of `wireVertices pol (q₀ :: q₁ :: rest)` are at Manhattan distance `1`. -/
theorem wireVertices_adj_succ (pol : Bool) {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)}
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, Cslib.Orthogonal.length e.1 e.2 = 1)
    (idx : ℕ) (hidx : idx + 1 < 144 + 160 * rest.length) :
    Cslib.Orthogonal.length
      ((wireVertices pol (q₀ :: q₁ :: rest))[idx]'(by rw [wireVertices_length]; omega))
      ((wireVertices pol (q₀ :: q₁ :: rest))[idx + 1]'(by rw [wireVertices_length]; exact hidx)) =
        1 := by
  have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
    hunit (q₀, q₁) (by simp [List.consecutivePairs])
  by_cases h143 : idx + 1 < 144
  · rw [wireVertices_getElem_lt pol q₀ q₁ rest idx (by omega),
      wireVertices_getElem_lt pol q₀ q₁ rest (idx + 1) h143,
      shiftGrid_length, rotPoint_length hd0]
    exact localWireStep_adj_succ pol h143
  · by_cases hEq : idx = 143
    · subst hEq
      have hrest_pos : 0 < rest.length := by omega
      rw [wireVertices_getElem_lt pol q₀ q₁ rest 143 (by omega),
        wireVertices_getElem_ge pol q₀ q₁ rest 144 (by omega) hidx,
        localWireStep_143, rotPoint_axis]
      simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_mul, add_zero]
      have hcp0 : ((q₁ :: rest).consecutivePairs[0]'(by
          rw [length_consecutivePairs_cons]; exact hrest_pos)).1 = q₁ := by
        rw [consecutivePairs_getElem_eq]
        rfl
      rw [hcp0]
      unfold shiftGrid Cslib.Orthogonal.length
      rw [isCardinalDir_iff] at hd0
      rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
    · push Not at h143
      have hge144 : 144 ≤ idx := by omega
      rw [wireVertices_getElem_ge pol q₀ q₁ rest idx hge144 (by omega),
        wireVertices_getElem_ge pol q₀ q₁ rest (idx + 1) (by omega) hidx]
      by_cases hmod : (idx - 144) % 160 < 159
      · have hdiv : (idx + 1 - 144) / 160 = (idx - 144) / 160 := by omega
        have hmod' : (idx + 1 - 144) % 160 = (idx - 144) % 160 + 1 := by omega
        simp only [hdiv, hmod']
        set e := (q₁ :: rest).consecutivePairs[(idx - 144) / 160]'(by
          rw [length_consecutivePairs_cons]; omega)
        have hde : IsCardinalDir (e.2.1 - e.1.1, e.2.2 - e.1.2) :=
          hunit e (List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem _))
        rw [isCardinalDir_iff] at hde
        unfold Cslib.Orthogonal.length
        rcases hde with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
          rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] <;> push_cast <;> omega
      · have hmod159 : (idx - 144) % 160 = 159 := by omega
        have hdiv : (idx + 1 - 144) / 160 = (idx - 144) / 160 + 1 := by omega
        have hmod0 : (idx + 1 - 144) % 160 = 0 := by omega
        simp only [hdiv, hmod159, hmod0, Nat.cast_zero, zero_mul, add_zero]
        let s := (idx - 144) / 160
        have hs1 : s + 1 < (q₁ :: rest).consecutivePairs.length := by
          rw [length_consecutivePairs_cons]; omega
        have hs0 : s < (q₁ :: rest).consecutivePairs.length := by omega
        have hcp0 := consecutivePairs_getElem_eq (q₁ :: rest) s hs0
        have hcp1 := consecutivePairs_getElem_eq (q₁ :: rest) (s + 1) hs1
        have hlink : ((q₁ :: rest).consecutivePairs[s + 1]'hs1).1 =
            ((q₁ :: rest).consecutivePairs[s]'hs0).2 := by
          rw [hcp0, hcp1]
        have hde : IsCardinalDir (((q₁ :: rest).consecutivePairs[s]'hs0).2.1 -
              ((q₁ :: rest).consecutivePairs[s]'hs0).1.1,
              ((q₁ :: rest).consecutivePairs[s]'hs0).2.2 -
              ((q₁ :: rest).consecutivePairs[s]'hs0).1.2) :=
          hunit _ (List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem _))
        change Cslib.Orthogonal.length
          (160 * ((q₁ :: rest).consecutivePairs[s]'hs0).1.1 +
            (159 : ℤ) * (((q₁ :: rest).consecutivePairs[s]'hs0).2.1 -
              ((q₁ :: rest).consecutivePairs[s]'hs0).1.1),
           160 * ((q₁ :: rest).consecutivePairs[s]'hs0).1.2 +
            (159 : ℤ) * (((q₁ :: rest).consecutivePairs[s]'hs0).2.2 -
              ((q₁ :: rest).consecutivePairs[s]'hs0).1.2))
          (160 * ((q₁ :: rest).consecutivePairs[s + 1]'hs1).1.1,
           160 * ((q₁ :: rest).consecutivePairs[s + 1]'hs1).1.2) = 1
        rw [hlink]
        rw [isCardinalDir_iff] at hde
        unfold Cslib.Orthogonal.length
        rcases hde with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- The first wire point (`r = 0`) is at Manhattan distance `1` from its loop tap center. -/
theorem wirePoints_zero_adj_tap (pol : Bool) {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)}
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, Cslib.Orthogonal.length e.1 e.2 = 1) :
    let dir := (q₁.1 - q₀.1, q₁.2 - q₀.2)
    Cslib.Orthogonal.length
      ((wirePoints pol (q₀ :: q₁ :: rest))[0]'(by rw [wirePoints_length]; omega))
      ((varLoopCenters q₀)[tapIndex dir pol]'(by
        rw [varLoopCenters_length]
        exact (tapIndex_spec
          (isCardinalDir_sub_of_length_eq_one (hunit (q₀, q₁) (by simp [List.consecutivePairs])))
          pol).1)) = 1 := by
  have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
    hunit (q₀, q₁) (by simp [List.consecutivePairs])
  dsimp only
  rw [wirePoints_getElem_eq pol q₀ q₁ rest 0 (by omega),
    wireVertices_getElem_lt pol q₀ q₁ rest 0 (by omega)]
  simp only [varLoopCenters, List.getElem_map, List.getElem_range]
  rw [shiftGrid_length]
  exact (localWireStep_tap_contact pol (by omega)
    (by have := (tapIndex_spec hd0 pol).1; omega) hd0).mpr ⟨rfl, rfl⟩

/-- The final wire center is at Manhattan distance `1` from the clause point `scaleGrid q_L`. -/
theorem wireCenters_last_adj_clause (pol : Bool) {q₀ q₁ : ℤ × ℤ} {rest : List (ℤ × ℤ)}
    (hunit : ∀ e ∈ (q₀ :: q₁ :: rest).consecutivePairs, Cslib.Orthogonal.length e.1 e.2 = 1) :
    let lastQ := (q₀ :: q₁ :: rest).getLast (by simp)
    Cslib.Orthogonal.length
      ((wireCenters pol (q₀ :: q₁ :: rest))[72 + 80 * rest.length - 1]'(by
        rw [wireCenters_length]; omega))
      (scaleGrid lastQ) = 1 := by
  dsimp only
  rw [wireCenters_getElem_eq pol q₀ q₁ rest (72 + 80 * rest.length - 1) (by omega)]
  cases rest with
  | nil =>
    have hd0 : IsCardinalDir (q₁.1 - q₀.1, q₁.2 - q₀.2) :=
      hunit (q₀, q₁) (by simp [List.consecutivePairs])
    rw [wireVertices_getElem_lt pol q₀ q₁ [] (2 * (72 + 80 * [].length - 1) + 1) (by simp)]
    have h143 : 2 * (72 + 80 * ([] : List (ℤ × ℤ)).length - 1) + 1 = 143 := rfl
    rw [h143, localWireStep_143, rotPoint_axis]
    simp only [List.getLast_cons_cons, List.getLast_singleton]
    unfold shiftGrid scaleGrid Cslib.Orthogonal.length
    rw [isCardinalDir_iff] at hd0
    rcases hd0 with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  | cons q₂ rest' =>
    rw [wireVertices_getElem_ge pol q₀ q₁ (q₂ :: rest')
      (2 * (72 + 80 * (q₂ :: rest').length - 1) + 1) (by simp; omega) (by simp; omega)]
    have hdiv : (2 * (72 + 80 * (q₂ :: rest').length - 1) + 1 - 144) / 160 = rest'.length := by
      simp only [List.length_cons]; omega
    have hmod : (2 * (72 + 80 * (q₂ :: rest').length - 1) + 1 - 144) % 160 = 159 := by
      simp only [List.length_cons]; omega
    simp only [hdiv, hmod]
    have hs : rest'.length < (q₁ :: q₂ :: rest').consecutivePairs.length := by
      rw [length_consecutivePairs_cons]; simp
    have hcp := consecutivePairs_getElem_eq (q₁ :: q₂ :: rest') rest'.length hs
    have hlast : (q₀ :: q₁ :: q₂ :: rest').getLast (by simp) =
        ((q₁ :: q₂ :: rest').consecutivePairs[rest'.length]'hs).2 := by
      rw [hcp, List.getLast_eq_getElem]
      simp
    have hde : IsCardinalDir
        (((q₁ :: q₂ :: rest').consecutivePairs[rest'.length]'hs).2.1 -
          ((q₁ :: q₂ :: rest').consecutivePairs[rest'.length]'hs).1.1,
         ((q₁ :: q₂ :: rest').consecutivePairs[rest'.length]'hs).2.2 -
          ((q₁ :: q₂ :: rest').consecutivePairs[rest'.length]'hs).1.2) :=
      hunit _ (List.mem_cons_of_mem (q₀, q₁) (List.getElem_mem _))
    rw [hlast]
    unfold scaleGrid Cslib.Orthogonal.length
    rw [isCardinalDir_iff] at hde
    rcases hde with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega

/-! ### Combinatorial forcing lemmas for variable loops and literal wires -/

/-- **Variable Loop Forcing**: If a subset `S ⊆ Fin 128` of loop centers covers every loop point
`r : Fin 128` via its two adjacent loop centers (`r` and `(r + 127) % 128`), then `|S| ≥ 64`;
moreover, equality `|S| = 64` forces `S` to be either all even indices (TRUE) or all odd indices
(FALSE). -/
theorem varLoop_unitCover_forcing (S : Finset (Fin 128))
    (hcov : ∀ r : Fin 128, r ∈ S ∨ ⟨(r.1 + 127) % 128, by omega⟩ ∈ S) :
    64 ≤ S.card ∧
    (S.card = 64 →
      (∀ c : Fin 128, c ∈ S ↔ c.1 % 2 = 0) ∨
      (∀ c : Fin 128, c ∈ S ↔ c.1 % 2 = 1)) := by
  let coverSet (c : Fin 128) : Finset (Fin 128) := {c, ⟨(c.1 + 1) % 128, by omega⟩}
  have hcover_card : ∀ c : Fin 128, (coverSet c).card = 2 := by
    intro c
    apply Finset.card_pair
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  have huniv_sub : (Finset.univ : Finset (Fin 128)) ⊆ S.biUnion coverSet := by
    intro r _
    rw [Finset.mem_biUnion]
    rcases hcov r with h1 | h2
    · exact ⟨r, h1, by simp [coverSet]⟩
    · refine ⟨⟨(r.1 + 127) % 128, by omega⟩, h2, ?_⟩
      simp only [coverSet, Finset.mem_insert, Finset.mem_singleton]
      right
      ext
      dsimp only
      omega
  have h128 : 128 ≤ 2 * S.card := by
    calc 128 = (Finset.univ : Finset (Fin 128)).card := by simp
      _ ≤ (S.biUnion coverSet).card := Finset.card_le_card huniv_sub
      _ ≤ ∑ c ∈ S, (coverSet c).card := Finset.card_biUnion_le
      _ = ∑ _c ∈ S, 2 := Finset.sum_congr rfl fun c _ => hcover_card c
      _ = 2 * S.card := by simp [mul_comm]
  refine ⟨by omega, fun hcard => ?_⟩
  have hno_adj : ∀ c ∈ S, (⟨(c.1 + 1) % 128, by omega⟩ : Fin 128) ∉ S := by
    intro c hc hnext
    let c' : Fin 128 := ⟨(c.1 + 1) % 128, by omega⟩
    have hne : c ≠ c' := by
      intro h; have := congrArg Fin.val h; dsimp only [c'] at this; omega
    have hS' : S = insert c (insert c' ((S.erase c).erase c')) := by
      ext x
      by_cases hx1 : x = c
      · subst hx1; simp [hc]
      · by_cases hx2 : x = c'
        · subst hx2
          simp only [Finset.mem_insert, hx1, false_or]
          exact ⟨fun _ => Or.inl trivial, fun _ => hnext⟩
        · simp [hx1, hx2]
    let R := (S.erase c).erase c'
    have hcard_pair : (coverSet c ∪ coverSet c').card ≤ 3 := by
      have hsub : coverSet c ∪ coverSet c' ⊆
          {c, c', ⟨(c'.1 + 1) % 128, by omega⟩} := by
        intro x hx
        simp only [coverSet, c', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with (rfl | rfl) | (rfl | rfl)
        · left; rfl
        · right; left; rfl
        · right; left; rfl
        · right; right; rfl
      exact (Finset.card_le_card hsub).trans (by
        calc ({c, c', ⟨(c'.1 + 1) % 128, by omega⟩} : Finset (Fin 128)).card
            ≤ ({c', ⟨(c'.1 + 1) % 128, by omega⟩} : Finset (Fin 128)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
          _ = 3 := rfl)
    have hlt : (S.biUnion coverSet).card < 128 := by
      have h1 : S.biUnion coverSet = (coverSet c ∪ coverSet c') ∪ R.biUnion coverSet := by
        rw [hS', Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_assoc]
      have hRcard : R.card = 62 := by
        have h1' : (S.erase c).card = 63 := by rw [Finset.card_erase_of_mem hc, hcard]
        have hc'm : c' ∈ S.erase c := Finset.mem_erase.mpr ⟨hne.symm, hnext⟩
        rw [Finset.card_erase_of_mem hc'm, h1']
      calc (S.biUnion coverSet).card
          = ((coverSet c ∪ coverSet c') ∪ R.biUnion coverSet).card := by rw [h1]
        _ ≤ (coverSet c ∪ coverSet c').card + (R.biUnion coverSet).card := Finset.card_union_le _ _
        _ ≤ 3 + ∑ x ∈ R, (coverSet x).card := Nat.add_le_add hcard_pair Finset.card_biUnion_le
        _ = 3 + ∑ _x ∈ R, 2 := by
            congr 1; exact Finset.sum_congr rfl fun x _ => hcover_card x
        _ = 127 := by simp [hRcard]
        _ < 128 := by omega
    have hge : 128 ≤ (S.biUnion coverSet).card := by simpa using Finset.card_le_card huniv_sub
    omega
  have hflip : ∀ c : Fin 128, (⟨(c.1 + 1) % 128, by omega⟩ : Fin 128) ∈ S ↔ c ∉ S := by
    intro c
    constructor
    · intro hnext hc
      exact hno_adj c hc hnext
    · intro hnot
      have h := hcov ⟨(c.1 + 1) % 128, by omega⟩
      rcases h with h1 | h2
      · exact h1
      · have heq : (⟨(((c.1 + 1) % 128) + 127) % 128, by omega⟩ : Fin 128) = c := by
          ext; dsimp only; omega
        rw [heq] at h2
        exact (hnot h2).elim
  by_cases h0 : (⟨0, by omega⟩ : Fin 128) ∈ S
  · left
    suffices ∀ n (hn : n < 128), (⟨n, hn⟩ : Fin 128) ∈ S ↔ n % 2 = 0 by
      intro c; exact this c.1 c.2
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => rfl, fun _ => h0⟩
    | succ n ih =>
      intro hn
      have hstep := hflip ⟨n, by omega⟩
      have hmod : (n + 1) % 128 = n + 1 := Nat.mod_eq_of_lt hn
      simp only [hmod] at hstep
      rw [hstep, ih (by omega)]
      omega
  · right
    suffices ∀ n (hn : n < 128), (⟨n, hn⟩ : Fin 128) ∈ S ↔ n % 2 = 1 by
      intro c; exact this c.1 c.2
    intro n
    induction n with
    | zero => intro _; exact ⟨fun h => (h0 h).elim, fun h => by omega⟩
    | succ n ih =>
      intro hn
      have hstep := hflip ⟨n, by omega⟩
      have hmod : (n + 1) % 128 = n + 1 := Nat.mod_eq_of_lt hn
      simp only [hmod] at hstep
      rw [hstep, ih (by omega)]
      omega

/-- **Literal Wire Forcing**: On a wire with `2 k` wire points and `2 k` wire centers (`k ≥ 1`),
if every wire point is covered by its adjacent wire centers (plus the loop tap center for point `0`
when `tapActive = true`), then `|S| ≥ k`; moreover, if `|S| = k` and the clause-covering final
center `2 k - 1` is chosen, then `tapActive = true`. -/
theorem wire_unitCover_forcing {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin (2 * k)))
    (tapActive : Bool)
    (hcov0 : tapActive = true ∨ ⟨0, by omega⟩ ∈ S)
    (hcovPos : ∀ r : Fin (2 * k), 0 < r.1 →
      (⟨r.1 - 1, by omega⟩ : Fin (2 * k)) ∈ S ∨ r ∈ S) :
    k ≤ S.card ∧
    (S.card = k → (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) ∈ S → tapActive = true) := by
  let coverSet (c : Fin (2 * k)) : Finset (Fin (2 * k)) :=
    if h : c.1 + 1 < 2 * k then {c, ⟨c.1 + 1, h⟩} else {c}
  have hcover_le2 : ∀ c : Fin (2 * k), (coverSet c).card ≤ 2 := by
    intro c
    simp only [coverSet]
    split_ifs
    · exact Finset.card_le_two
    · simp
  have hcover_last : (coverSet ⟨2 * k - 1, by omega⟩).card = 1 := by
    simp only [coverSet]
    rw [dite_eq_right_iff.mpr (fun h => by omega)]
    simp
  have hpos_sub : (Finset.univ.filter fun r : Fin (2 * k) => 0 < r.1) ⊆ S.biUnion coverSet := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Finset.mem_biUnion]
    rcases hcovPos r hr with hprev | hcur
    · refine ⟨⟨r.1 - 1, by omega⟩, hprev, ?_⟩
      simp only [coverSet]
      split_ifs with hlt
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        ext; dsimp only; omega
      · omega
    · refine ⟨r, hcur, ?_⟩
      simp only [coverSet]
      split_ifs <;> simp
  have hpos_card : (Finset.univ.filter fun r : Fin (2 * k) => 0 < r.1).card = 2 * k - 1 := by
    have hcomp : Finset.univ.filter (fun r : Fin (2 * k) => 0 < r.1) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext ⟨rv, hrv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
        Fin.mk.injEq]
      omega
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have h2k_sub : 2 * k - 1 ≤ 2 * S.card := by
    calc 2 * k - 1
        = (Finset.univ.filter fun r : Fin (2 * k) => 0 < r.1).card := hpos_card.symm
      _ ≤ (S.biUnion coverSet).card := Finset.card_le_card hpos_sub
      _ ≤ ∑ c ∈ S, (coverSet c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S, 2 := Finset.sum_le_sum fun c _ => hcover_le2 c
      _ = 2 * S.card := by simp [mul_comm]
  refine ⟨by omega, fun hcard hlast => ?_⟩
  by_contra htap
  have htap_false : tapActive = false := by cases tapActive <;> simp_all
  have h0_mem : (⟨0, by omega⟩ : Fin (2 * k)) ∈ S := by
    rcases hcov0 with h | h
    · rw [htap_false] at h; contradiction
    · exact h
  have hall_sub : (Finset.univ : Finset (Fin (2 * k))) ⊆ S.biUnion coverSet := by
    intro r _
    by_cases hr0 : r.1 = 0
    · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr_eq, Finset.mem_biUnion]
      refine ⟨⟨0, by omega⟩, h0_mem, ?_⟩
      simp only [coverSet]
      split_ifs <;> simp
    · exact hpos_sub (by simp [Nat.pos_of_ne_zero hr0])
  let lastC : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  have hlt : (S.biUnion coverSet).card ≤ 2 * k - 1 := by
    calc (S.biUnion coverSet).card
        ≤ ∑ c ∈ S, (coverSet c).card := Finset.card_biUnion_le
      _ = (coverSet lastC).card + ∑ c ∈ S.erase lastC, (coverSet c).card :=
          (Finset.add_sum_erase S (fun c => (coverSet c).card) hlast).symm
      _ ≤ 1 + ∑ _c ∈ S.erase lastC, 2 :=
          Nat.add_le_add (le_of_eq hcover_last)
            (Finset.sum_le_sum fun c _ => hcover_le2 c)
      _ = 1 + 2 * (S.erase lastC).card := by simp [mul_comm]
      _ = 1 + 2 * (k - 1) := by rw [Finset.card_erase_of_mem hlast, hcard]
      _ = 2 * k - 1 := by omega
  have hge : 2 * k ≤ (S.biUnion coverSet).card := by
    simpa using Finset.card_le_card hall_sub
  omega

/-! ### Geometric isolation lemmas on `160`-scaled orthogonal unit segments -/

/-- A point `z` parameterized as `160 • a + t • (b - a)` with `0 ≤ t ≤ 160` on a unit grid edge
`(a, b)` satisfies `realPoint z / 160 ∈ segment a b`. -/
theorem scaled_step_mem_segment {a b : ℤ × ℤ} (_hunit : Cslib.Orthogonal.length a b = 1)
    {t : ℤ} (ht0 : 0 ≤ t) (ht160 : t ≤ 160) :
    let z : ℤ × ℤ := (160 * a.1 + t * (b.1 - a.1), 160 * a.2 + t * (b.2 - a.2))
    (((z.1 : ℝ) / 160), ((z.2 : ℝ) / 160)) ∈ Cslib.Orthogonal.segment a b := by
  dsimp only
  refine ⟨1 - (t : ℝ) / 160, (t : ℝ) / 160, ?_, ?_, ?_, ?_⟩
  · have : (t : ℝ) ≤ 160 := by exact_mod_cast ht160
    linarith
  · have : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
    linarith
  · ring
  · ext <;> simp only [Cslib.Orthogonal.realPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
      push_cast <;> ring

/-- If a point `z₁` lies inside the `L∞` box `160 • q + [-49, 49]²` and `z₂` lies on the scaled
unit segment `160 • a + t • (b - a)` (`0 ≤ t ≤ 160`, `length a b = 1`), and `length z₁ z₂ ≤ 1`,
then `q` must be one of the endpoints `a` or `b`. -/
theorem box49_axis_contact {q a b z₁ : ℤ × ℤ} {t : ℤ}
    (hunit : Cslib.Orthogonal.length a b = 1)
    (ht0 : 0 ≤ t) (ht160 : t ≤ 160)
    (hbox : (z₁.1 - 160 * q.1).natAbs ≤ 49 ∧ (z₁.2 - 160 * q.2).natAbs ≤ 49)
    (hclose : Cslib.Orthogonal.length z₁
      (160 * a.1 + t * (b.1 - a.1), 160 * a.2 + t * (b.2 - a.2)) ≤ 1) :
    q = a ∨ q = b := by
  have hd : IsCardinalDir (b.1 - a.1, b.2 - a.2) := hunit
  rw [isCardinalDir_iff] at hd
  unfold Cslib.Orthogonal.length at hclose
  rcases hd with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨h1, h2⟩ <;> rw [h1, h2] at hclose
  · have hq2 : q.2 = a.2 := by omega
    have hq1 : q.1 = a.1 ∨ q.1 = a.1 + 1 := by omega
    rcases hq1 with hq1 | hq1
    · left; ext <;> omega
    · right; ext <;> omega
  · have hq2 : q.2 = a.2 := by omega
    have hq1 : q.1 = a.1 ∨ q.1 = a.1 - 1 := by omega
    rcases hq1 with hq1 | hq1
    · left; ext <;> omega
    · right; ext <;> omega
  · have hq1 : q.1 = a.1 := by omega
    have hq2 : q.2 = a.2 ∨ q.2 = a.2 + 1 := by omega
    rcases hq2 with hq2 | hq2
    · left; ext <;> omega
    · right; ext <;> omega
  · have hq1 : q.1 = a.1 := by omega
    have hq2 : q.2 = a.2 ∨ q.2 = a.2 - 1 := by omega
    rcases hq2 with hq2 | hq2
    · left; ext <;> omega
    · right; ext <;> omega

/-- If two points `z₁, z₂` lie on scaled unit segments `160 • a₁ + t₁ • (b₁ - a₁)` and
`160 • a₂ + t₂ • (b₂ - a₂)` (`0 ≤ t₁, t₂ ≤ 160`) and `length z₁ z₂ ≤ 1`, then either the two unit
segments coincide (`{a₁, b₁} = {a₂, b₂}`) or there is a common endpoint `q ∈ {a₁, b₁} ∩ {a₂, b₂}`
with both `z₁` and `z₂` within `L∞` distance `1` of `scaleGrid q`. -/
theorem axis_segment_unit_contact {a₁ b₁ a₂ b₂ : ℤ × ℤ} {t₁ t₂ : ℤ}
    (hu₁ : Cslib.Orthogonal.length a₁ b₁ = 1) (hu₂ : Cslib.Orthogonal.length a₂ b₂ = 1)
    (ht₁0 : 0 ≤ t₁) (ht₁160 : t₁ ≤ 160) (ht₂0 : 0 ≤ t₂) (ht₂160 : t₂ ≤ 160)
    (hclose : Cslib.Orthogonal.length
      (160 * a₁.1 + t₁ * (b₁.1 - a₁.1), 160 * a₁.2 + t₁ * (b₁.2 - a₁.2))
      (160 * a₂.1 + t₂ * (b₂.1 - a₂.1), 160 * a₂.2 + t₂ * (b₂.2 - a₂.2)) ≤ 1) :
    let z₁ : ℤ × ℤ := (160 * a₁.1 + t₁ * (b₁.1 - a₁.1), 160 * a₁.2 + t₁ * (b₁.2 - a₁.2))
    let z₂ : ℤ × ℤ := (160 * a₂.1 + t₂ * (b₂.1 - a₂.1), 160 * a₂.2 + t₂ * (b₂.2 - a₂.2))
    ((a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂)) ∨
    ∃ q : ℤ × ℤ, (q = a₁ ∨ q = b₁) ∧ (q = a₂ ∨ q = b₂) ∧
      (z₁.1 - 160 * q.1).natAbs ≤ 1 ∧ (z₁.2 - 160 * q.2).natAbs ≤ 1 ∧
      (z₂.1 - 160 * q.1).natAbs ≤ 1 ∧ (z₂.2 - 160 * q.2).natAbs ≤ 1 := by
  set z₁ : ℤ × ℤ := (160 * a₁.1 + t₁ * (b₁.1 - a₁.1), 160 * a₁.2 + t₁ * (b₁.2 - a₁.2))
  set z₂ : ℤ × ℤ := (160 * a₂.1 + t₂ * (b₂.1 - a₂.1), 160 * a₂.2 + t₂ * (b₂.2 - a₂.2))
  have hd₁ : IsCardinalDir (b₁.1 - a₁.1, b₁.2 - a₁.2) := hu₁
  have hd₂ : IsCardinalDir (b₂.1 - a₂.1, b₂.2 - a₂.2) := hu₂
  rw [isCardinalDir_iff] at hd₁ hd₂
  have hclose' : (z₂.1 - z₁.1).natAbs + (z₂.2 - z₁.2).natAbs ≤ 1 := hclose
  have hz1_1 : z₁.1 = 160 * a₁.1 + t₁ * (b₁.1 - a₁.1) := rfl
  have hz1_2 : z₁.2 = 160 * a₁.2 + t₁ * (b₁.2 - a₁.2) := rfl
  have hz2_1 : z₂.1 = 160 * a₂.1 + t₂ * (b₂.1 - a₂.1) := rfl
  have hz2_2 : z₂.2 = 160 * a₂.2 + t₂ * (b₂.2 - a₂.2) := rfl
  have h1 : (a₁.2 = b₁.2 ∧ z₁.2 = 160 * a₁.2 ∧
      160 * min a₁.1 b₁.1 ≤ z₁.1 ∧ z₁.1 ≤ 160 * (min a₁.1 b₁.1 + 1) ∧
      max a₁.1 b₁.1 = min a₁.1 b₁.1 + 1) ∨
      (a₁.1 = b₁.1 ∧ z₁.1 = 160 * a₁.1 ∧
      160 * min a₁.2 b₁.2 ≤ z₁.2 ∧ z₁.2 ≤ 160 * (min a₁.2 b₁.2 + 1) ∧
      max a₁.2 b₁.2 = min a₁.2 b₁.2 + 1) := by
    rcases hd₁ with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> rcases h with ⟨hx, hy⟩ <;>
      rw [hx] at hz1_1 <;> rw [hy] at hz1_2
    · left; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · left; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · right; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · right; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have h2 : (a₂.2 = b₂.2 ∧ z₂.2 = 160 * a₂.2 ∧
      160 * min a₂.1 b₂.1 ≤ z₂.1 ∧ z₂.1 ≤ 160 * (min a₂.1 b₂.1 + 1) ∧
      max a₂.1 b₂.1 = min a₂.1 b₂.1 + 1) ∨
      (a₂.1 = b₂.1 ∧ z₂.1 = 160 * a₂.1 ∧
      160 * min a₂.2 b₂.2 ≤ z₂.2 ∧ z₂.2 ≤ 160 * (min a₂.2 b₂.2 + 1) ∧
      max a₂.2 b₂.2 = min a₂.2 b₂.2 + 1) := by
    rcases hd₂ with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> rcases h with ⟨hx, hy⟩ <;>
      rw [hx] at hz2_1 <;> rw [hy] at hz2_2
    · left; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · left; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · right; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
    · right; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  rcases h1 with ⟨hy1, hz1y, hz1lo, hz1hi, hspan1⟩ | ⟨hx1, hz1x, hz1lo, hz1hi, hspan1⟩ <;>
    rcases h2 with ⟨hy2, hz2y, hz2lo, hz2hi, hspan2⟩ | ⟨hx2, hz2x, hz2lo, hz2hi, hspan2⟩
  · -- Horizontal vs Horizontal
    have hyeq : a₁.2 = a₂.2 := by omega
    by_cases hxeq : min a₁.1 b₁.1 = min a₂.1 b₂.1
    · left
      by_cases hab1 : a₁.1 ≤ b₁.1 <;> by_cases hab2 : a₂.1 ≤ b₂.1
      · left; constructor <;> ext <;> omega
      · right; constructor <;> ext <;> omega
      · right; constructor <;> ext <;> omega
      · left; constructor <;> ext <;> omega
    · right
      have hcase : min a₁.1 b₁.1 + 1 = min a₂.1 b₂.1 ∨ min a₂.1 b₂.1 + 1 = min a₁.1 b₁.1 := by
        omega
      rcases hcase with hc | hc
      · refine ⟨(min a₂.1 b₂.1, a₁.2), ?_, ?_, by omega, by omega, by omega, by omega⟩
        · by_cases hab1 : a₁.1 ≤ b₁.1
          · right; ext <;> omega
          · left; ext <;> omega
        · by_cases hab2 : a₂.1 ≤ b₂.1
          · left; ext <;> omega
          · right; ext <;> omega
      · refine ⟨(min a₁.1 b₁.1, a₁.2), ?_, ?_, by omega, by omega, by omega, by omega⟩
        · by_cases hab1 : a₁.1 ≤ b₁.1
          · left; ext <;> omega
          · right; ext <;> omega
        · by_cases hab2 : a₂.1 ≤ b₂.1
          · right; ext <;> omega
          · left; ext <;> omega
  · -- Horizontal vs Vertical
    right
    refine ⟨(a₂.1, a₁.2), ?_, ?_, by omega, by omega, by omega, by omega⟩
    · have hx : a₂.1 = min a₁.1 b₁.1 ∨ a₂.1 = min a₁.1 b₁.1 + 1 := by omega
      rcases hx with hx | hx
      · by_cases hab1 : a₁.1 ≤ b₁.1
        · left; ext <;> omega
        · right; ext <;> omega
      · by_cases hab1 : a₁.1 ≤ b₁.1
        · right; ext <;> omega
        · left; ext <;> omega
    · have hy : a₁.2 = min a₂.2 b₂.2 ∨ a₁.2 = min a₂.2 b₂.2 + 1 := by omega
      rcases hy with hy | hy
      · by_cases hab2 : a₂.2 ≤ b₂.2
        · left; ext <;> omega
        · right; ext <;> omega
      · by_cases hab2 : a₂.2 ≤ b₂.2
        · right; ext <;> omega
        · left; ext <;> omega
  · -- Vertical vs Horizontal
    right
    refine ⟨(a₁.1, a₂.2), ?_, ?_, by omega, by omega, by omega, by omega⟩
    · have hy : a₂.2 = min a₁.2 b₁.2 ∨ a₂.2 = min a₁.2 b₁.2 + 1 := by omega
      rcases hy with hy | hy
      · by_cases hab1 : a₁.2 ≤ b₁.2
        · left; ext <;> omega
        · right; ext <;> omega
      · by_cases hab1 : a₁.2 ≤ b₁.2
        · right; ext <;> omega
        · left; ext <;> omega
    · have hx : a₁.1 = min a₂.1 b₂.1 ∨ a₁.1 = min a₂.1 b₂.1 + 1 := by omega
      rcases hx with hx | hx
      · by_cases hab2 : a₂.1 ≤ b₂.1
        · left; ext <;> omega
        · right; ext <;> omega
      · by_cases hab2 : a₂.1 ≤ b₂.1
        · right; ext <;> omega
        · left; ext <;> omega
  · -- Vertical vs Vertical
    have hxeq : a₁.1 = a₂.1 := by omega
    by_cases hyeq : min a₁.2 b₁.2 = min a₂.2 b₂.2
    · left
      by_cases hab1 : a₁.2 ≤ b₁.2 <;> by_cases hab2 : a₂.2 ≤ b₂.2
      · left; constructor <;> ext <;> omega
      · right; constructor <;> ext <;> omega
      · right; constructor <;> ext <;> omega
      · left; constructor <;> ext <;> omega
    · right
      have hcase : min a₁.2 b₁.2 + 1 = min a₂.2 b₂.2 ∨ min a₂.2 b₂.2 + 1 = min a₁.2 b₁.2 := by
        omega
      rcases hcase with hc | hc
      · refine ⟨(a₁.1, min a₂.2 b₂.2), ?_, ?_, by omega, by omega, by omega, by omega⟩
        · by_cases hab1 : a₁.2 ≤ b₁.2
          · right; ext <;> omega
          · left; ext <;> omega
        · by_cases hab2 : a₂.2 ≤ b₂.2
          · left; ext <;> omega
          · right; ext <;> omega
      · refine ⟨(a₁.1, min a₁.2 b₁.2), ?_, ?_, by omega, by omega, by omega, by omega⟩
        · by_cases hab1 : a₁.2 ≤ b₁.2
          · left; ext <;> omega
          · right; ext <;> omega
        · by_cases hab2 : a₂.2 ≤ b₂.2
          · right; ext <;> omega
          · left; ext <;> omega

/-- The midpoint of a unit lattice segment lies in its real segment and is never an integer grid
point (`realPoint q`). -/
theorem midpoint_mem_segment_and_not_realPoint {a b : ℤ × ℤ}
    (hunit : Cslib.Orthogonal.length a b = 1) :
    let m : ℝ × ℝ := (((a.1 : ℝ) + (b.1 : ℝ)) / 2, ((a.2 : ℝ) + (b.2 : ℝ)) / 2)
    m ∈ Cslib.Orthogonal.segment a b ∧ ∀ q : ℤ × ℤ, m ≠ Cslib.Orthogonal.realPoint q := by
  dsimp only
  refine ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
  · ext <;> simp only [Cslib.Orthogonal.realPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
      ring
  · intro q heq
    have h1 : ((a.1 : ℝ) + (b.1 : ℝ)) / 2 = (q.1 : ℝ) := congrArg Prod.fst heq
    have h2 : ((a.2 : ℝ) + (b.2 : ℝ)) / 2 = (q.2 : ℝ) := congrArg Prod.snd heq
    have hz1 : a.1 + b.1 = 2 * q.1 := by
      have : (a.1 : ℝ) + (b.1 : ℝ) = 2 * (q.1 : ℝ) := by linarith
      exact_mod_cast this
    have hz2 : a.2 + b.2 = 2 * q.2 := by
      have : (a.2 : ℝ) + (b.2 : ℝ) = 2 * (q.2 : ℝ) := by linarith
      exact_mod_cast this
    unfold Cslib.Orthogonal.length at hunit
    omega

end

end Papers.arxiv_2603_05286
