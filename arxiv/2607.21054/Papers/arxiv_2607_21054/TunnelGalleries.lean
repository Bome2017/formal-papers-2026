module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.Coordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Tunnel Galleries and Odd-Coordinate Galleries on `Ã₂`

Defines the six directional monotone tunnel gallery predicates on `Ã₂`, proves that every
monotone gallery within an `(α + β)`-, `β`-, or `α`-tunnel is minimal, unfolded, and has word
type `γᵢ(n)` or `δⱼ(n)` (`tunnels`, `tunnelsbeta`, `tunnelsalpha`), and verifies that for odd `n`
the odd-coordinate word `coordOddWord n m` defines a minimal unfolded gallery decomposing into a
monotone `β`-tunnel segment from `1` to `coordOdd n 0` followed by a monotone `α`-tunnel segment
to `coordOdd n m`.

## Main declarations

- `Papers.arxiv_2607_21054.MovesRightInAlphaBeta`,
  `Papers.arxiv_2607_21054.MovesLeftInAlphaBeta`,
  `Papers.arxiv_2607_21054.MovesUpRightInBeta`,
  `Papers.arxiv_2607_21054.MovesDownLeftInBeta`,
  `Papers.arxiv_2607_21054.MovesDownRightInAlpha`,
  `Papers.arxiv_2607_21054.MovesUpLeftInAlpha`: directional monotone tunnel gallery predicates.
- `Papers.arxiv_2607_21054.typeList_of_movesRightInAlphaBeta`,
  `Papers.arxiv_2607_21054.typeList_of_movesLeftInAlphaBeta`,
  `Papers.arxiv_2607_21054.typeList_of_movesUpRightInBeta`,
  `Papers.arxiv_2607_21054.typeList_of_movesDownLeftInBeta`,
  `Papers.arxiv_2607_21054.typeList_of_movesDownRightInAlpha`,
  `Papers.arxiv_2607_21054.typeList_of_movesUpLeftInAlpha` (and `*.isMinimal`, `*.isUnfolded`):
  word-type, minimality, and non-folding characterizations of monotone tunnel galleries.
- `Papers.arxiv_2607_21054.coordOdd_betaTunnel_gallery`,
  `Papers.arxiv_2607_21054.coordOdd_alphaTunnel_gallery`: minimal unfolded monotone `β`- and
  `α`-tunnel galleries realizing odd-`n` coordinates `coordOdd n m`.

## Source correspondence

- `Shadows.tex` (`arXiv:2607.21054`): Sections 3.1–3.3, lines
  `401–440` (`tunnels`, `tunnelsbeta`, `tunnelsalpha`) and `484–550` (odd-`n` tunnel galleries).
-/

public section

namespace Papers.arxiv_2607_21054

/-! ### Monotone tunnel galleries (`tunnels`, `tunnelsbeta`, `tunnelsalpha`) -/

/-- A gallery moving right within an `(α + β)`-tunnel (`⟨barycenter _, α⟩` increases). -/
def MovesRightInAlphaBeta {len : ℕ} (γ : cs.CombinatorialGallery len) : Prop :=
  (∃ t : ℤ, ∀ r, γ.alcoves r ∈ gammaTunnel rootAlphaBeta t) ∧ ∀ k : Fin len,
    inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlpha <
      inner ℝ (barycenter (γ.alcoves k.succ)) rootAlpha

/-- A gallery moving left within an `(α + β)`-tunnel (`⟨barycenter _, α⟩` decreases). -/
def MovesLeftInAlphaBeta {len : ℕ} (γ : cs.CombinatorialGallery len) : Prop :=
  (∃ t : ℤ, ∀ r, γ.alcoves r ∈ gammaTunnel rootAlphaBeta t) ∧ ∀ k : Fin len,
    inner ℝ (barycenter (γ.alcoves k.succ)) rootAlpha <
      inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlpha

/-- A gallery moving up-right within a `β`-tunnel (`⟨barycenter _, α + β⟩` increases). -/
def MovesUpRightInBeta {len : ℕ} (γ : cs.CombinatorialGallery len) : Prop :=
  (∃ t : ℤ, ∀ r, γ.alcoves r ∈ gammaTunnel rootBeta t) ∧ ∀ k : Fin len,
    inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlphaBeta <
      inner ℝ (barycenter (γ.alcoves k.succ)) rootAlphaBeta

/-- A gallery moving down-left within a `β`-tunnel (`⟨barycenter _, α + β⟩` decreases). -/
def MovesDownLeftInBeta {len : ℕ} (γ : cs.CombinatorialGallery len) : Prop :=
  (∃ t : ℤ, ∀ r, γ.alcoves r ∈ gammaTunnel rootBeta t) ∧ ∀ k : Fin len,
    inner ℝ (barycenter (γ.alcoves k.succ)) rootAlphaBeta <
      inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlphaBeta

/-- A gallery moving down-right within an `α`-tunnel (`⟨barycenter _, α + β⟩` decreases). -/
def MovesDownRightInAlpha {len : ℕ} (γ : cs.CombinatorialGallery len) : Prop :=
  (∃ t : ℤ, ∀ r, γ.alcoves r ∈ gammaTunnel rootAlpha t) ∧ ∀ k : Fin len,
    inner ℝ (barycenter (γ.alcoves k.succ)) rootAlphaBeta <
      inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlphaBeta

/-- A gallery moving up-left within an `α`-tunnel (`⟨barycenter _, α + β⟩` increases). -/
def MovesUpLeftInAlpha {len : ℕ} (γ : cs.CombinatorialGallery len) : Prop :=
  (∃ t : ℤ, ∀ r, γ.alcoves r ∈ gammaTunnel rootAlpha t) ∧ ∀ k : Fin len,
    inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlphaBeta <
      inner ℝ (barycenter (γ.alcoves k.succ)) rootAlphaBeta

theorem MovesRightInAlphaBeta_def {len : ℕ} (γ : cs.CombinatorialGallery len) :
    MovesRightInAlphaBeta γ ↔ (∃ t, ∀ r, γ.alcoves r ∈ gammaTunnel rootAlphaBeta t) ∧
      ∀ k : Fin len, inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlpha <
        inner ℝ (barycenter (γ.alcoves k.succ)) rootAlpha := Iff.rfl

theorem MovesLeftInAlphaBeta_def {len : ℕ} (γ : cs.CombinatorialGallery len) :
    MovesLeftInAlphaBeta γ ↔ (∃ t, ∀ r, γ.alcoves r ∈ gammaTunnel rootAlphaBeta t) ∧
      ∀ k : Fin len, inner ℝ (barycenter (γ.alcoves k.succ)) rootAlpha <
        inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlpha := Iff.rfl

theorem MovesUpRightInBeta_def {len : ℕ} (γ : cs.CombinatorialGallery len) :
    MovesUpRightInBeta γ ↔ (∃ t, ∀ r, γ.alcoves r ∈ gammaTunnel rootBeta t) ∧
      ∀ k : Fin len, inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlphaBeta <
        inner ℝ (barycenter (γ.alcoves k.succ)) rootAlphaBeta := Iff.rfl

theorem MovesDownLeftInBeta_def {len : ℕ} (γ : cs.CombinatorialGallery len) :
    MovesDownLeftInBeta γ ↔ (∃ t, ∀ r, γ.alcoves r ∈ gammaTunnel rootBeta t) ∧
      ∀ k : Fin len, inner ℝ (barycenter (γ.alcoves k.succ)) rootAlphaBeta <
        inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlphaBeta := Iff.rfl

theorem MovesDownRightInAlpha_def {len : ℕ} (γ : cs.CombinatorialGallery len) :
    MovesDownRightInAlpha γ ↔ (∃ t, ∀ r, γ.alcoves r ∈ gammaTunnel rootAlpha t) ∧
      ∀ k : Fin len, inner ℝ (barycenter (γ.alcoves k.succ)) rootAlphaBeta <
        inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlphaBeta := Iff.rfl

theorem MovesUpLeftInAlpha_def {len : ℕ} (γ : cs.CombinatorialGallery len) :
    MovesUpLeftInAlpha γ ↔ (∃ t, ∀ r, γ.alcoves r ∈ gammaTunnel rootAlpha t) ∧
      ∀ k : Fin len, inner ℝ (barycenter (γ.alcoves k.castSucc)) rootAlphaBeta <
        inner ℝ (barycenter (γ.alcoves k.succ)) rootAlphaBeta := Iff.rfl

private theorem epsParity_add_pm_one (m d : ℤ) (hd : d = 1 ∨ d = -1) :
    epsParity (m + d) = 1 - epsParity m := by
  by_cases hm : Even m <;> rcases hd with rfl | rfl <;>
    simp [epsParity_def, hm, Int.even_add, show ¬Even (-1 : ℤ) by decide]

private def deltaStep0 (j : ZMod 6) (k : ZMod 3) : ℤ × ℤ :=
  if j = 0 then (if k = 0 then (2, -1) else if k = 1 then (0, 1) else (0, -1))
  else if j = 1 then (if k = 0 then (0, 1) else if k = 1 then (0, -1) else (-2, 1))
  else if j = 2 then (if k = 0 then (0, -1) else if k = 1 then (2, -1) else (0, 1))
  else if j = 3 then (if k = 0 then (-2, 1) else if k = 1 then (0, 1) else (0, -1))
  else if j = 4 then (if k = 0 then (0, 1) else if k = 1 then (0, -1) else (2, -1))
  else (if k = 0 then (0, -1) else if k = 1 then (-2, 1) else (0, 1))

private def expectedK (dir : Fin 6) (j : ZMod 6) : ZMod 3 :=
  if dir.val = 0 then 1 - (j.val : ZMod 3) else if dir.val = 1 then 2 - (j.val : ZMod 3)
  else if dir.val = 2 then ((j.val / 2 : ℕ) : ZMod 3)
  else if dir.val = 3 then 2 + ((j.val / 2 : ℕ) : ZMod 3)
  else if dir.val = 4 then 1 + (((j.val + 1) / 2 : ℕ) : ZMod 3)
  else (((j.val + 1) / 2 : ℕ) : ZMod 3)

private abbrev dirStep (dir : Fin 6) : ZMod 3 :=
  if dir.val = 1 ∨ dir.val = 2 ∨ dir.val = 4 then 1 else -1

private abbrev dirRoot (dir : Fin 6) : E :=
  if dir.val = 0 ∨ dir.val = 1 then rootAlphaBeta
  else if dir.val = 2 ∨ dir.val = 3 then rootBeta else rootAlpha

private abbrev dirMonoRoot (dir : Fin 6) : E :=
  if dir.val = 0 ∨ dir.val = 1 then rootAlpha else rootAlphaBeta

private abbrev dirInc (dir : Fin 6) : Bool := dir.val = 0 ∨ dir.val = 2 ∨ dir.val = 5

private def tunnelDeltaOk (dir : Fin 6) (j : ZMod 6) (k : ZMod 3) : Bool :=
  let d := deltaStep0 j k; let dn := d.1; let dm := d.2
  let de : ℤ := if j.val % 2 = 0 then 1 else -1
  if dir.val = 0 then decide (dn = 0 ∧ 0 < 3 * (dn + dm) - de)
  else if dir.val = 1 then decide (dn = 0 ∧ 3 * (dn + dm) - de < 0)
  else if dir.val = 2 then decide (dm + de = 0 ∧ 0 < 3 * dn - 2 * de)
  else if dir.val = 3 then decide (dm + de = 0 ∧ 3 * dn - 2 * de < 0)
  else if dir.val = 4 then decide (dn + dm - de = 0 ∧ 3 * dn - 2 * de < 0)
  else decide (dn + dm - de = 0 ∧ 0 < 3 * dn - 2 * de)

private theorem tunnelDeltaOk_spec : ∀ (dir : Fin 6) (j : ZMod 6) (k : ZMod 3),
    tunnelDeltaOk dir j k = true → k = expectedK dir j ∧
      expectedK dir (j + ((deltaStep0 j k).2 + 2 * (deltaStep0 j k).1 : ℤ)) =
        expectedK dir j + dirStep dir := by
  decide

private theorem deltaStep0_dm_pm_one : ∀ (j : ZMod 6) (k : ZMod 3),
    (deltaStep0 j k).2 = 1 ∨ (deltaStep0 j k).2 = -1 := by decide

private theorem fin6_eq_cases (dir : Fin 6) :
    dir = 0 ∨ dir = 1 ∨ dir = 2 ∨ dir = 3 ∨ dir = 4 ∨ dir = 5 := by fin_cases dir <;> decide

private theorem fin6_vals : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧
    (3 : Fin 6).val = 3 ∧ (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 := by decide

private theorem inner_step_tunnel_table (dir : Fin 6) {n : ℤ} (hn : Even n) (m : ℤ) (k : ZMod 3)
    (htun : ∃ t : ℤ, coordEven n m ∈ gammaTunnel (dirRoot dir) t ∧
      coordEven (coordStepEven n m k).1 (coordStepEven n m k).2 ∈ gammaTunnel (dirRoot dir) t)
    (hdir : let x := inner ℝ (barycenter (coordEven n m)) (dirMonoRoot dir)
      let y := inner ℝ (barycenter (coordEven (coordStepEven n m k).1
        (coordStepEven n m k).2)) (dirMonoRoot dir)
      if dirInc dir then x < y else y < x) :
    k = expectedK dir ((m + 2 * n : ℤ) : ZMod 6) ∧
    expectedK dir (((coordStepEven n m k).2 + 2 * (coordStepEven n m k).1 : ℤ) : ZMod 6) =
      expectedK dir ((m + 2 * n : ℤ) : ZMod 6) + dirStep dir := by
  obtain ⟨u, rfl⟩ := hn; set j : ZMod 6 := ((m + 2 * (u + u) : ℤ) : ZMod 6)
  have hjv : ((j.val : ℤ) : ZMod 6) = j := by exact_mod_cast ZMod.natCast_zmod_val j
  set dn := (deltaStep0 j k).1; set dm := (deltaStep0 j k).2
  set s1 := coordStepEven (u + u) m k
  have hstep : s1.1 = (u + u) + dn ∧ s1.2 = m + dm := by
    have hrel : s1 = ((u + u) + dn, m + dm) := by
      simp only [s1, coordStepEven_def, deltaStep0, dn, dm]
      change (let j' : ZMod 6 := (m + 2 * (u + u) : ℤ); _) = _
      dsimp only; change (if j = 0 then _ else _) = _; split_ifs <;> ext <;> omega
    exact ⟨congrArg Prod.fst hrel, congrArg Prod.snd hrel⟩
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
    (show ((m + 2 * (u + u) - (j.val : ℤ) : ℤ) : ZMod 6) = 0 by
      rw [Int.cast_sub, hjv]; exact sub_self _)
  have hde : (1 - epsParity m) - epsParity m = if j.val % 2 = 0 then 1 else -1 := by
    rw [show m = (j.val : ℤ) + 2 * (3 * q - 2 * u) by omega, epsParity_add_two_mul,
      epsParity_def]; simp only [Int.even_natCast, Nat.even_iff]; split_ifs <;> decide
  have heps1 : epsParity s1.2 = 1 - epsParity m :=
    hstep.2 ▸ epsParity_add_pm_one m dm (deltaStep0_dm_pm_one j k)
  have hn0 : Even (u + u) := ⟨u, rfl⟩; have hn' : Even s1.1 := coordStepEven_even hn0 m k
  have hib0 := inner_barycenter_coordEven hn0 m; have hib1 := inner_barycenter_coordEven hn' s1.2
  have : (s1.1 : ℝ) = ((u + u : ℤ) : ℝ) + dn := by exact_mod_cast hstep.1
  have : (s1.2 : ℝ) = (m : ℝ) + dm := by exact_mod_cast hstep.2
  have : (epsParity s1.2 : ℝ) = 1 - (epsParity m : ℝ) := by exact_mod_cast heps1
  have hd_ab : 6 * (inner ℝ (barycenter (coordEven s1.1 s1.2)) rootAlphaBeta -
      inner ℝ (barycenter (coordEven (u + u) m)) rootAlphaBeta) =
      3 * (dn : ℝ) - 2 * (1 - (epsParity m : ℝ) - epsParity m) := by linarith [hib0.1, hib1.1]
  have hd_a : 6 * (inner ℝ (barycenter (coordEven s1.1 s1.2)) rootAlpha -
      inner ℝ (barycenter (coordEven (u + u) m)) rootAlpha) =
      3 * ((dn : ℝ) + dm) - (1 - (epsParity m : ℝ) - epsParity m) := by
    linarith [hib0.2.2, hib1.2.2]
  have hok : tunnelDeltaOk dir j k = true := by
    rcases htun with ⟨t, h1, h2⟩; dsimp only [dn, dm] at hd_ab hd_a
    rcases fin6_eq_cases dir with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fin6_vals, dirRoot, dirMonoRoot, dirInc, tunnelDeltaOk, Nat.reduceEqDiff,
        or_false, or_true, ↓reduceIte, decide_eq_true_eq] at h1 h2 hdir ⊢ <;>
      simp only [mem_gammaTunnel_alphaBeta_coordEven_iff hn0,
        mem_gammaTunnel_alphaBeta_coordEven_iff hn', mem_gammaTunnel_beta_coordEven_iff hn0,
        mem_gammaTunnel_beta_coordEven_iff hn', mem_gammaTunnel_alpha_coordEven_iff hn0,
        mem_gammaTunnel_alpha_coordEven_iff hn'] at h1 h2 <;>
      exact ⟨by omega, by rw [← hde, ← Int.cast_lt (R := ℝ)]; push_cast; linarith⟩
  have hnext_j : ((s1.2 + 2 * s1.1 : ℤ) : ZMod 6) = j + (dm + 2 * dn : ℤ) := by
    rw [hstep.1, hstep.2]; push_cast; simp only [j]; push_cast; ring
  change k = expectedK dir j ∧ _ = expectedK dir j + dirStep dir
  rw [hnext_j]; exact tunnelDeltaOk_spec dir j k hok

private theorem getElem_gammaWord : ∀ (n : ℕ) (i : ZMod 3) (r : ℕ) (hr : r < n),
    (gammaWord i n)[r]'(by simpa using hr) = i + r
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => by simp
  | n + 1, i, r + 1, hr => by
    simp only [gammaWord_succ, List.getElem_cons_succ]
    rw [getElem_gammaWord n (i + 1) r (Nat.lt_of_succ_lt_succ hr)]; push_cast; ring

private theorem getElem_deltaWord : ∀ (n : ℕ) (j : ZMod 3) (r : ℕ) (hr : r < n),
    (deltaWord j n)[r]'(by simpa using hr) = j - r
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => by simp
  | n + 1, j, r + 1, hr => by
    simp only [deltaWord_succ, List.getElem_cons_succ]
    rw [getElem_deltaWord n (j - 1) r (Nat.lt_of_succ_lt_succ hr)]; push_cast; ring

private theorem alcoves_eq_take_of_noFold {len : ℕ} {γ : cs.CombinatorialGallery len}
    (hnoFold : ∀ k : Fin len, γ.alcoves k.succ ≠ γ.alcoves k.castSucc) (m : ℕ) (hm : m ≤ len) :
    γ.alcoves ⟨m, Nat.lt_succ_of_le hm⟩ = γ.startAlcove * cs.wordProd (γ.typeList.take m) := by
  induction m with
  | zero => simp [CoxeterSystem.CombinatorialGallery.startAlcove_def]
  | succ m ih =>
    have htake : γ.typeList.take (m + 1) = γ.typeList.take m ++ [γ.panelType ⟨m, hm⟩] := by
      refine List.ext_getElem (by simp; omega) fun r hr1 _ ↦ ?_
      rw [List.length_take, γ.length_typeList, Nat.min_eq_left hm] at hr1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr1) with hrm | rfl
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
      · simp [List.getElem_append_right, CoxeterSystem.CombinatorialGallery.typeList_def]
    rw [htake, cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc,
      ← ih (Nat.le_of_succ_le hm)]
    exact (γ.step_eq ⟨m, hm⟩).resolve_left (hnoFold ⟨m, hm⟩)

private theorem dir_properties (dir : Fin 6) {len : ℕ} {γ : cs.CombinatorialGallery len}
    (htun : ∃ t : ℤ, ∀ r : Fin (len + 1), γ.alcoves r ∈ gammaTunnel (dirRoot dir) t)
    (hdir : ∀ k : Fin len,
      let x := inner ℝ (barycenter (γ.alcoves k.castSucc)) (dirMonoRoot dir)
      let y := inner ℝ (barycenter (γ.alcoves k.succ)) (dirMonoRoot dir)
      if dirInc dir then x < y else y < x) :
    (dirStep dir = 1 → (∃ i : ZMod 3, γ.typeList = gammaWord i len) ∧ γ.IsMinimal) ∧
    (dirStep dir = -1 → (∃ i : ZMod 3, γ.typeList = deltaWord i len) ∧ γ.IsMinimal) := by
  have hnoFold : ∀ k : Fin len, γ.alcoves k.succ ≠ γ.alcoves k.castSucc := fun k hk ↦ by
    have h := hdir k; dsimp only at h; rw [hk] at h; split_ifs at h <;> exact lt_irrefl _ h
  have hstep_k (r : ℕ) (hr : r + 1 < len) :
      γ.panelType ⟨r + 1, hr⟩ = γ.panelType ⟨r, Nat.lt_of_succ_lt hr⟩ + dirStep dir := by
    let k0 : Fin len := ⟨r, Nat.lt_of_succ_lt hr⟩; let k1 : Fin len := ⟨r + 1, hr⟩
    obtain ⟨n0, m0, hn0, hc0⟩ := exists_coordEven (γ.alcoves k0.castSucc)
    let p0 := coordStepEven n0 m0 (γ.panelType k0)
    have hc1 : γ.alcoves k1.castSucc = coordEven p0.1 p0.2 := by
      change γ.alcoves k0.succ = _
      rw [(γ.step_eq k0).resolve_left (hnoFold k0), ← hc0, ← s_def, coordEven_mul_s hn0]
    have hc2 : γ.alcoves k1.succ = coordEven (coordStepEven p0.1 p0.2 (γ.panelType k1)).1
        (coordStepEven p0.1 p0.2 (γ.panelType k1)).2 := by
      rw [(γ.step_eq k1).resolve_left (hnoFold k1), hc1, ← s_def,
        coordEven_mul_s (coordStepEven_even hn0 m0 (γ.panelType k0))]
    rcases htun with ⟨t, ht⟩
    have hs0 := inner_step_tunnel_table dir hn0 m0 (γ.panelType k0)
      ⟨t, hc0 ▸ ht k0.castSucc, hc1 ▸ ht k0.succ⟩
      (by dsimp only; rw [hc0, ← show γ.alcoves k0.succ = _ from hc1]; exact hdir k0)
    have hs1 := inner_step_tunnel_table dir (coordStepEven_even hn0 m0 (γ.panelType k0))
      p0.2 (γ.panelType k1) ⟨t, hc1 ▸ ht k1.castSucc, hc2 ▸ ht k1.succ⟩
      (by dsimp only; rw [← hc1, ← hc2]; exact hdir k1)
    rw [hs1.1, hs0.2, hs0.1]
  have hval (hpos : 0 < len) (r : ℕ) (hr : r < len) :
      γ.panelType ⟨r, hr⟩ = γ.panelType ⟨0, hpos⟩ + (r : ZMod 3) * dirStep dir := by
    induction r with
    | zero => simp
    | succ r ih => rw [hstep_k r hr, ih (Nat.lt_of_succ_lt hr)]; push_cast; ring
  have hmin_of (hred : cs.IsReduced γ.typeList) : γ.IsMinimal := by
    have htake := alcoves_eq_take_of_noFold hnoFold len le_rfl
    rw [List.take_of_length_le γ.length_typeList.le] at htake
    have hend : γ.endAlcove = γ.startAlcove * cs.wordProd γ.typeList := by
      simpa [CoxeterSystem.CombinatorialGallery.endAlcove_def, Fin.last] using htake
    rw [CoxeterSystem.CombinatorialGallery.isMinimal_iff, hend, inv_mul_cancel_left, hred.eq,
      γ.length_typeList]
  have hbuild (w : ZMod 3 → ℕ → List (ZMod 3)) (hwlen : ∀ i, (w i len).length = len)
      (hwget : ∀ (i : ZMod 3) (r : ℕ) (hr : r < len),
        (w i len)[r]'(by rw [hwlen]; exact hr) = i + (r : ZMod 3) * dirStep dir)
      (hred : ∀ i, cs.IsReduced (w i len)) :
      (∃ i : ZMod 3, γ.typeList = w i len) ∧ γ.IsMinimal := by
    have ht : ∃ i : ZMod 3, γ.typeList = w i len := by
      cases len with
      | zero =>
        exact ⟨0, (List.eq_nil_of_length_eq_zero γ.length_typeList).trans
          (List.eq_nil_of_length_eq_zero (hwlen 0)).symm⟩
      | succ l =>
        refine ⟨γ.panelType 0, List.ext_getElem (by rw [γ.length_typeList, hwlen]) fun r hr _ ↦ ?_⟩
        have hrl : r < l + 1 := by rwa [← γ.length_typeList]
        rw [hwget _ r hrl]
        simp only [CoxeterSystem.CombinatorialGallery.typeList_def, List.getElem_ofFn]
        exact hval (Nat.succ_pos l) r hrl
    exact ⟨ht, let ⟨i, hi⟩ := ht; hmin_of (hi ▸ hred i)⟩
  exact ⟨fun hds ↦ hbuild gammaWord (fun i ↦ length_gammaWord i len)
    (fun i r hr ↦ by rw [getElem_gammaWord len i r hr, hds, mul_one])
    (fun i ↦ isReduced_gammaWord i len),
    fun hds ↦ hbuild deltaWord (fun i ↦ length_deltaWord i len)
      (fun i r hr ↦ by rw [getElem_deltaWord len i r hr, hds, mul_neg_one, sub_eq_add_neg])
      (fun i ↦ isReduced_deltaWord i len)⟩

/-- Lemma `tunnels` (`Shadows.tex:401`, right): type of a gallery moving right in `(α + β)`. -/
theorem typeList_of_movesRightInAlphaBeta {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesRightInAlphaBeta γ) : ∃ i : ZMod 3, γ.typeList = deltaWord i len :=
  ((dir_properties 0 h.1 h.2).2 rfl).1

/-- Lemma `tunnels` (`Shadows.tex:401`, left): type of a gallery moving left in `(α + β)`. -/
theorem typeList_of_movesLeftInAlphaBeta {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesLeftInAlphaBeta γ) : ∃ i : ZMod 3, γ.typeList = gammaWord i len :=
  ((dir_properties 1 h.1 h.2).1 rfl).1

/-- Lemma `tunnelsbeta` (`Shadows.tex:420`, up-right): gallery moving up-right in `β`. -/
theorem typeList_of_movesUpRightInBeta {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesUpRightInBeta γ) : ∃ i : ZMod 3, γ.typeList = gammaWord i len :=
  ((dir_properties 2 h.1 h.2).1 rfl).1

/-- Lemma `tunnelsbeta` (`Shadows.tex:420`, down-left): gallery moving down-left in `β`. -/
theorem typeList_of_movesDownLeftInBeta {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesDownLeftInBeta γ) : ∃ i : ZMod 3, γ.typeList = deltaWord i len :=
  ((dir_properties 3 h.1 h.2).2 rfl).1

/-- Lemma `tunnelsalpha` (`Shadows.tex:432`, down-right): gallery moving down-right in `α`. -/
theorem typeList_of_movesDownRightInAlpha {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesDownRightInAlpha γ) : ∃ i : ZMod 3, γ.typeList = gammaWord i len :=
  ((dir_properties 4 h.1 h.2).1 rfl).1

/-- Lemma `tunnelsalpha` (`Shadows.tex:432`, up-left): gallery moving up-left in `α`. -/
theorem typeList_of_movesUpLeftInAlpha {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesUpLeftInAlpha γ) : ∃ i : ZMod 3, γ.typeList = deltaWord i len :=
  ((dir_properties 5 h.1 h.2).2 rfl).1

theorem MovesRightInAlphaBeta.isMinimal {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesRightInAlphaBeta γ) : γ.IsMinimal := ((dir_properties 0 h.1 h.2).2 rfl).2

theorem MovesLeftInAlphaBeta.isMinimal {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesLeftInAlphaBeta γ) : γ.IsMinimal := ((dir_properties 1 h.1 h.2).1 rfl).2

theorem MovesUpRightInBeta.isMinimal {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesUpRightInBeta γ) : γ.IsMinimal := ((dir_properties 2 h.1 h.2).1 rfl).2

theorem MovesDownLeftInBeta.isMinimal {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesDownLeftInBeta γ) : γ.IsMinimal := ((dir_properties 3 h.1 h.2).2 rfl).2

theorem MovesDownRightInAlpha.isMinimal {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesDownRightInAlpha γ) : γ.IsMinimal := ((dir_properties 4 h.1 h.2).1 rfl).2

theorem MovesUpLeftInAlpha.isMinimal {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesUpLeftInAlpha γ) : γ.IsMinimal := ((dir_properties 5 h.1 h.2).2 rfl).2

theorem MovesRightInAlphaBeta.isUnfolded {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesRightInAlphaBeta γ) : γ.IsUnfolded := h.isMinimal.isUnfolded

theorem MovesLeftInAlphaBeta.isUnfolded {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesLeftInAlphaBeta γ) : γ.IsUnfolded := h.isMinimal.isUnfolded

theorem MovesUpRightInBeta.isUnfolded {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesUpRightInBeta γ) : γ.IsUnfolded := h.isMinimal.isUnfolded

theorem MovesDownLeftInBeta.isUnfolded {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesDownLeftInBeta γ) : γ.IsUnfolded := h.isMinimal.isUnfolded

theorem MovesDownRightInAlpha.isUnfolded {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesDownRightInAlpha γ) : γ.IsUnfolded := h.isMinimal.isUnfolded

theorem MovesUpLeftInAlpha.isUnfolded {len : ℕ} {γ : cs.CombinatorialGallery len}
    (h : MovesUpLeftInAlpha γ) : γ.IsUnfolded := h.isMinimal.isUnfolded

/-! ### Odd-coordinate tunnel galleries (`Shadows.tex:484-550`) -/

private theorem take_gammaWord : ∀ (i : ZMod 3) {k n : ℕ}, k ≤ n →
    (gammaWord i n).take k = gammaWord i k
  | _, 0, _, _ => by simp
  | _, _ + 1, 0, hk => absurd hk (Nat.not_succ_le_zero _)
  | i, k + 1, n + 1, hk => by
    simp only [gammaWord_succ, List.take_succ_cons]; congr 1
    exact take_gammaWord (i + 1) (Nat.le_of_succ_le_succ hk)

private theorem take_deltaWord : ∀ (j : ZMod 3) {k n : ℕ}, k ≤ n →
    (deltaWord j n).take k = deltaWord j k
  | _, 0, _, _ => by simp
  | _, _ + 1, 0, hk => absurd hk (Nat.not_succ_le_zero _)
  | j, k + 1, n + 1, hk => by
    simp only [deltaWord_succ, List.take_succ_cons]; congr 1
    exact take_deltaWord (j - 1) (Nat.le_of_succ_le_succ hk)

private noncomputable def prefixEven (n : ℤ) : W :=
  cs.wordProd (if 0 ≤ n then gammaWord 0 n.toNat else deltaWord 2 (-n).toNat)

private noncomputable def suffixEven (a : ZMod 3) (m : ℤ) : W :=
  cs.wordProd (if 0 ≤ m then deltaWord a m.toNat else gammaWord (a + 1) (-m).toNat)

private theorem coordOdd_eq_prefix_mul_suffix (a b : ℤ) :
    coordOdd a b = prefixEven a * suffixEven ((a : ZMod 3) + 1) b := by
  rw [coordOdd_def, prefixEven, suffixEven, ← cs.wordProd_append]; congr 1
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
    simp [coordOddWord_def, ha, hb, add_assoc, one_add_one_eq_two]

private theorem coord_zero_eq_prefixEven (k : ℤ) : coord k 0 = prefixEven k := by
  by_cases hk : Even k
  · rw [coord_of_even hk, coordEven_def, prefixEven]; congr 1
    by_cases h0 : 0 ≤ k <;> simp [coordEvenWord_def, h0]
  · rw [coord_of_odd_eq_coordOdd (Int.not_even_iff_odd.mp hk), coordOdd_eq_prefix_mul_suffix,
      suffixEven]; simp

private theorem mem_gammaTunnel_of_six_eq {w : W} {γ : E} {k eps t : ℤ}
    (heps : eps = 0 ∨ eps = 1)
    (h6 : 6 * inner ℝ (barycenter w) γ = 6 * (k : ℝ) + 2 + 2 * (eps : ℝ)) :
    w ∈ gammaTunnel γ t ↔ k = t := by
  have he : (0 : ℝ) ≤ eps ∧ (eps : ℝ) ≤ 1 := by rcases heps with rfl | rfl <;> norm_num
  rw [mem_gammaTunnel_iff]; refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨by linarith, by linarith⟩⟩
  have : (t : ℤ) < k + 1 := by exact_mod_cast (by linarith : (t : ℝ) < k + 1)
  have : (k : ℤ) < t + 1 := by exact_mod_cast (by linarith : (k : ℝ) < t + 1)
  omega

private theorem inner_barycenter_coord_zero (k : ℤ) : coord k 0 ∈ gammaTunnel rootBeta 0 ∧
    3 * (k : ℝ) + 4 ≤ 6 * inner ℝ (barycenter (coord k 0)) rootAlphaBeta ∧
    6 * inner ℝ (barycenter (coord k 0)) rootAlphaBeta ≤ 3 * (k : ℝ) + 5 := by
  by_cases hk : Even k
  · rw [coord_of_even hk]; have h6 := inner_barycenter_coordEven hk 0
    rw [epsParity_zero, Int.cast_zero, mul_zero, sub_zero, add_zero] at h6
    exact ⟨(mem_gammaTunnel_beta_coordEven_iff hk 0 0).mpr (by simp),
      by linarith [h6.1], by linarith [h6.1]⟩
  · have hk1 : Even (k + 1) := by
      simpa [coordInv_fst, epsParity_zero] using (even_coordInv_fst_iff k 0).mpr hk
    have h6 := inner_barycenter_coordEven hk1 (-1); rw [epsParity_neg_one] at h6; push_cast at h6
    rw [coord_of_odd (Int.not_even_iff_odd.mp hk), coordInv_fst, coordInv_snd, epsParity_zero,
      add_zero, sub_zero, neg_zero, zero_sub]
    exact ⟨(mem_gammaTunnel_beta_coordEven_iff hk1 (-1) 0).mpr (by simp),
      by linarith [h6.1], by linarith [h6.1]⟩

private theorem inner_alphaBeta_coord_zero_lt_succ (k : ℤ) :
    inner ℝ (barycenter (coord k 0)) rootAlphaBeta <
      inner ℝ (barycenter (coord (k + 1) 0)) rootAlphaBeta := by
  have h1 := (inner_barycenter_coord_zero k).2.2
  have h2 := (inner_barycenter_coord_zero (k + 1)).2.1; push_cast at h2; linarith

private theorem inner_barycenter_coordOdd {n : ℤ} (hn : Odd n) (j : ℤ) :
    6 * inner ℝ (barycenter (coordOdd n j)) rootAlphaBeta = 3 * ((n : ℝ) + j) + 5 - epsParity j ∧
    6 * inner ℝ (barycenter (coordOdd n j)) rootAlpha = 3 * (n : ℝ) + 1 - 2 * epsParity j := by
  rw [coordOdd_eq_coordEven_coordInv hn j]
  have h6 := inner_barycenter_coordEven
    ((even_coordInv_fst_iff n j).mpr (Int.not_even_iff_odd.mpr hn)) (coordInv n j).2
  have heps : (epsParity (-j - 1) : ℝ) = 1 - epsParity j := by
    exact_mod_cast (by have := epsParity_add_neg_sub_one j; omega : epsParity (-j - 1) = 1 - _)
  rw [coordInv_fst, coordInv_snd] at h6 ⊢; push_cast at h6
  exact ⟨by linarith [h6.1], by linarith [h6.2.2]⟩

private theorem mem_gammaTunnel_alpha_coordOdd {n : ℤ} (hn : Odd n) (j : ℤ) :
    coordOdd n j ∈ gammaTunnel rootAlpha ((n - 1) / 2) := by
  obtain ⟨t, rfl⟩ := hn; have h6 := (inner_barycenter_coordOdd ⟨t, rfl⟩ j).2
  have heps : 1 - epsParity j = 0 ∨ 1 - epsParity j = 1 := by
    rcases epsParity_zero_or_one j with hj | hj <;> [right; left] <;> omega
  rw [show (2 * t + 1 - 1) / 2 = t by omega]
  exact (mem_gammaTunnel_of_six_eq heps (by rw [h6]; push_cast; ring :
    6 * inner ℝ (barycenter (coordOdd (2 * t + 1) j)) rootAlpha =
      6 * (t : ℝ) + 2 + 2 * ((1 - epsParity j : ℤ) : ℝ))).mpr rfl

private theorem inner_alphaBeta_coordOdd_lt_succ {n : ℤ} (hn : Odd n) (j : ℤ) :
    inner ℝ (barycenter (coordOdd n j)) rootAlphaBeta <
      inner ℝ (barycenter (coordOdd n (j + 1))) rootAlphaBeta := by
  have h1 := (inner_barycenter_coordOdd hn j).1
  have h2 := (inner_barycenter_coordOdd hn (j + 1)).1
  have hdiff : (epsParity (j + 1) : ℝ) - epsParity j ≤ 1 := by
    rcases epsParity_zero_or_one j with h | h <;>
      rcases epsParity_zero_or_one (j + 1) with h' | h' <;> rw [h, h'] <;> norm_num
  push_cast at h2; linarith

private theorem not_hasFoldAt_of_isMinimal {len : ℕ} {γ : cs.CombinatorialGallery len}
    (hmin : γ.IsMinimal) (k : Fin len) : γ.alcoves k.succ ≠ γ.alcoves k.castSucc := by
  intro hk
  cases len with
  | zero => exact Fin.elim0 k
  | succ m =>
    let γ' : cs.CombinatorialGallery m :=
      { alcoves := fun i ↦ if i.val ≤ k.val then γ.alcoves i.castSucc else γ.alcoves i.succ
        panelType := fun i ↦ if i.val < k.val then γ.panelType i.castSucc else γ.panelType i.succ
        step_eq := fun i ↦ by
          by_cases h1 : i.val + 1 ≤ k.val
          · have h0 : i.val ≤ k.val := by omega
            have hlt : i.val < k.val := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, hlt, ↓reduceIte]
            exact γ.step_eq i.castSucc
          · by_cases h2 : i.val = k.val
            · have h0 : i.val ≤ k.val := h2.le
              have hlt : ¬(i.val < k.val) := by omega
              simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, hlt, ↓reduceIte]
              have hcast : γ.alcoves i.castSucc.castSucc = γ.alcoves i.succ.castSucc := by
                have hki : i.castSucc.castSucc = k.castSucc := Fin.ext (by simp [h2])
                have his : i.succ.castSucc = k.succ := Fin.ext (by simp [h2])
                rw [hki, his, hk]
              rw [hcast]
              exact γ.step_eq i.succ
            · have h0 : ¬(i.val ≤ k.val) := by omega
              have hlt : ¬(i.val < k.val) := by omega
              simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, hlt, ↓reduceIte]
              exact γ.step_eq i.succ }
    have hstart : γ'.startAlcove = γ.startAlcove := by
      simp [CoxeterSystem.CombinatorialGallery.startAlcove_def, γ']
    have hend : γ'.endAlcove = γ.endAlcove := by
      simp only [CoxeterSystem.CombinatorialGallery.endAlcove_def, γ', Fin.val_last]
      split_ifs with hm
      · have hkm : k = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hkm
        exact hk.symm
      · rfl
    have h1 := (γ.isMinimal_iff).mp hmin
    have h2 := γ'.length_inv_mul_endAlcove_le
    rw [hstart, hend, h1] at h2
    omega

private theorem ofWord_alcoves_eq {c₀ : W} {ω : List (ZMod 3)} (hred : cs.IsReduced ω)
    (r : Fin (ω.length + 1)) :
    (CoxeterSystem.CombinatorialGallery.ofWord (cs := cs) c₀ ω).alcoves r =
      c₀ * cs.wordProd (ω.take r.val) := by
  have hnoFold : ∀ k : Fin ω.length,
      (CoxeterSystem.CombinatorialGallery.ofWord (cs := cs) c₀ ω).alcoves k.succ ≠
        (CoxeterSystem.CombinatorialGallery.ofWord (cs := cs) c₀ ω).alcoves k.castSucc :=
    not_hasFoldAt_of_isMinimal
      (CoxeterSystem.CombinatorialGallery.ofWord_isMinimal_of_isReduced hred)
  simpa [CoxeterSystem.CombinatorialGallery.ofWord_startAlcove,
    CoxeterSystem.CombinatorialGallery.ofWord_typeList] using
    alcoves_eq_take_of_noFold hnoFold r.val (Nat.lt_succ_iff.mp r.isLt)

/-- Section 3.3 (`Shadows.tex:486-488`): for odd `n`, the `β`-tunnel gallery from `1` to
`coordOdd n 0` is minimal, unfolded, ends at an upwards-facing alcove, and moves monotonically
within the origin `β`-tunnel. -/
theorem coordOdd_betaTunnel_gallery {n : ℤ} (hn : Odd n) :
    let wβ := if 0 ≤ n then gammaWord 0 n.toNat else deltaWord 2 (-n).toNat
    let γβ := CoxeterSystem.CombinatorialGallery.ofWord (cs := cs) 1 wβ
    γβ.startAlcove = 1 ∧ γβ.endAlcove = coordOdd n 0 ∧ IsUpwardsFacing (coordOdd n 0) ∧
      γβ.IsMinimal ∧ γβ.IsUnfolded ∧
      (0 < n → MovesUpRightInBeta γβ) ∧ (n < 0 → MovesDownLeftInBeta γβ) := by
  intro wβ γβ
  have hred : cs.IsReduced wβ := by
    dsimp only [wβ]; split_ifs <;> [exact isReduced_gammaWord _ _; exact isReduced_deltaWord _ _]
  have hend : γβ.endAlcove = coordOdd n 0 := by
    rw [CoxeterSystem.CombinatorialGallery.ofWord_endAlcove, one_mul, coordOdd_def]
    by_cases hn0 : 0 ≤ n <;> simp [wβ, coordOddWord_def, hn0]
  have hup : IsUpwardsFacing (coordOdd n 0) := by
    rw [isUpwardsFacing_iff, ← hend, CoxeterSystem.CombinatorialGallery.ofWord_endAlcove, one_mul,
      hred.eq]
    obtain ⟨t, ht⟩ := hn; by_cases hn0 : 0 ≤ n
    · simp only [wβ, hn0, ↓reduceIte, length_gammaWord]; exact ⟨t.toNat, by omega⟩
    · simp only [wβ, hn0, ↓reduceIte, length_deltaWord]; exact ⟨(-t - 1).toNat, by omega⟩
  refine ⟨CoxeterSystem.CombinatorialGallery.ofWord_startAlcove _ _, hend, hup,
    CoxeterSystem.CombinatorialGallery.ofWord_isMinimal_of_isReduced hred,
    CoxeterSystem.CombinatorialGallery.ofWord_isUnfolded _ _, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have halc (r : Fin (wβ.length + 1)) : γβ.alcoves r = coord (r.val : ℤ) 0 := by
      have hle : r.val ≤ n.toNat := by
        have := r.isLt; simp only [wβ, hpos.le, ↓reduceIte, length_gammaWord] at this; omega
      have hw : wβ = gammaWord 0 n.toNat := by simp [wβ, hpos.le]
      have htake : wβ.take r.val = gammaWord 0 r.val :=
        (congrArg (List.take r.val) hw).trans (take_gammaWord 0 hle)
      rw [ofWord_alcoves_eq hred, one_mul, htake, coord_zero_eq_prefixEven, prefixEven,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), show (r.val : ℤ).toNat = r.val by omega]
    refine ⟨⟨0, fun r ↦ halc r ▸ (inner_barycenter_coord_zero r.val).1⟩, fun k ↦ ?_⟩
    rw [halc k.castSucc, halc k.succ]; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    exact inner_alphaBeta_coord_zero_lt_succ k.val
  · have hn0 : ¬(0 ≤ n) := not_le.mpr hneg
    have halc (r : Fin (wβ.length + 1)) : γβ.alcoves r = coord (-(r.val : ℤ)) 0 := by
      have hle : r.val ≤ (-n).toNat := by
        have := r.isLt; simp only [wβ, hn0, ↓reduceIte, length_deltaWord] at this; omega
      have hw : wβ = deltaWord 2 (-n).toNat := by simp [wβ, hn0]
      have htake : wβ.take r.val = deltaWord 2 r.val :=
        (congrArg (List.take r.val) hw).trans (take_deltaWord 2 hle)
      rw [ofWord_alcoves_eq hred, one_mul, htake, coord_zero_eq_prefixEven, prefixEven]
      by_cases hr0 : r.val = 0
      · simp [hr0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          show (-(-(r.val : ℤ))).toNat = r.val by omega]
    refine ⟨⟨0, fun r ↦ halc r ▸ (inner_barycenter_coord_zero (-(r.val : ℤ))).1⟩, fun k ↦ ?_⟩
    rw [halc k.castSucc, halc k.succ]; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    have hlt := inner_alphaBeta_coord_zero_lt_succ (-((k.val : ℤ) + 1))
    rwa [show -((k.val : ℤ) + 1) + 1 = -(k.val : ℤ) by ring] at hlt

/-- Section 3.3 (`Shadows.tex:488-498`): for odd `n`, the `α`-tunnel gallery from `coordOdd n 0`
to `coordOdd n m` is minimal, unfolded, and moves monotonically within the `α`-tunnel containing
`coordOdd n 0`. -/
theorem coordOdd_alphaTunnel_gallery {n : ℤ} (hn : Odd n) (m : ℤ) :
    let wα := if 0 ≤ m then deltaWord ((n : ZMod 3) + 1) m.toNat
      else gammaWord ((n : ZMod 3) + 2) (-m).toNat
    let γα := CoxeterSystem.CombinatorialGallery.ofWord (cs := cs) (coordOdd n 0) wα
    γα.startAlcove = coordOdd n 0 ∧ γα.endAlcove = coordOdd n m ∧
      γα.IsMinimal ∧ γα.IsUnfolded ∧
      (0 ≤ m → MovesUpLeftInAlpha γα) ∧ (m < 0 → MovesDownRightInAlpha γα) := by
  intro wα γα
  have hred : cs.IsReduced wα := by
    dsimp only [wα]; split_ifs <;> [exact isReduced_deltaWord _ _; exact isReduced_gammaWord _ _]
  have hend : γα.endAlcove = coordOdd n m := by
    rw [CoxeterSystem.CombinatorialGallery.ofWord_endAlcove, coordOdd_def, coordOdd_def,
      ← cs.wordProd_append]
    congr 1; by_cases hn0 : 0 ≤ n <;> by_cases hm0 : 0 ≤ m <;> simp [wα, coordOddWord_def, hn0, hm0]
  refine ⟨CoxeterSystem.CombinatorialGallery.ofWord_startAlcove _ _, hend,
    CoxeterSystem.CombinatorialGallery.ofWord_isMinimal_of_isReduced hred,
    CoxeterSystem.CombinatorialGallery.ofWord_isUnfolded _ _, fun hm0 ↦ ?_, fun hm0 ↦ ?_⟩
  · have halc (r : Fin (wα.length + 1)) : γα.alcoves r = coordOdd n (r.val : ℤ) := by
      have hle : r.val ≤ m.toNat := by
        have := r.isLt; simp only [wα, hm0, ↓reduceIte, length_deltaWord] at this; omega
      have hw : wα = deltaWord ((n : ZMod 3) + 1) m.toNat := by simp [wα, hm0]
      have htake : wα.take r.val = deltaWord ((n : ZMod 3) + 1) r.val :=
        (congrArg (List.take r.val) hw).trans (take_deltaWord _ hle)
      rw [ofWord_alcoves_eq hred, htake, coordOdd_eq_prefix_mul_suffix,
        coordOdd_eq_prefix_mul_suffix]
      simp [suffixEven, show (0 : ℤ) ≤ (r.val : ℤ) by omega]
    refine ⟨⟨(n - 1) / 2, fun r ↦ halc r ▸ mem_gammaTunnel_alpha_coordOdd hn r.val⟩, fun k ↦ ?_⟩
    rw [halc k.castSucc, halc k.succ]; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    exact inner_alphaBeta_coordOdd_lt_succ hn k.val
  · have hnm : ¬(0 ≤ m) := not_le.mpr hm0
    have halc (r : Fin (wα.length + 1)) : γα.alcoves r = coordOdd n (-(r.val : ℤ)) := by
      have hle : r.val ≤ (-m).toNat := by
        have := r.isLt; simp only [wα, hnm, ↓reduceIte, length_gammaWord] at this; omega
      have hw : wα = gammaWord ((n : ZMod 3) + 2) (-m).toNat := by simp [wα, hnm]
      have htake : wα.take r.val = gammaWord ((n : ZMod 3) + 2) r.val :=
        (congrArg (List.take r.val) hw).trans (take_gammaWord _ hle)
      rw [ofWord_alcoves_eq hred, htake, coordOdd_eq_prefix_mul_suffix,
        coordOdd_eq_prefix_mul_suffix]
      by_cases hr0 : r = 0
      · subst hr0; simp [suffixEven]
      · simp [suffixEven, hr0, add_assoc, one_add_one_eq_two]
    refine ⟨⟨(n - 1) / 2, fun r ↦ halc r ▸ mem_gammaTunnel_alpha_coordOdd hn (-(r.val : ℤ))⟩,
      fun k ↦ ?_⟩
    rw [halc k.castSucc, halc k.succ]; simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
    have hlt := inner_alphaBeta_coordOdd_lt_succ hn (-((k.val : ℤ) + 1))
    rwa [show -((k.val : ℤ) + 1) + 1 = -(k.val : ℤ) by ring] at hlt

end Papers.arxiv_2607_21054
