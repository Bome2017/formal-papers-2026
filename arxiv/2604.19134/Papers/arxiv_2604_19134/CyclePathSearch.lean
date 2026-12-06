module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2604_19134.SzegedyWalk

/-!
# Arc Search on Cycle Graphs and Path Graphs

Formalizes Section 4 ("Arc search on cycle graphs and path graphs") of Sho Kubota and
Kiyoto Yoshino, *Arc search in graphs via Szegedy walks* (`arXiv:2604.19134v1`,
`main_02.tex`).

On any finite simple graph `G` of maximum degree at most `2` (and in particular on the cycle
graph $C_n$ for $n \ge 3$ and the path graph $P_n$ for $n \ge 2$), each vertex has degree $1$ or
$2$, so no constructive interference of probability amplitudes occurs under the edge-signed
Szegedy walk $U_{\sigma_a}$: at every time step $\tau \ge 0$ and every arc $w$, the state amplitude
$(U_{\sigma_a}^\tau \mathbf{j})_w$ remains $\pm |\mathcal{A}|^{-1/2}$ and the success probability
remains constant at $|\mathcal{A}|^{-1}$ ($\frac{1}{2n}$ for $C_n$ and $\frac{1}{2n - 2}$ for
$P_n$).

## Main declarations

- **General maximum-degree-2 Szegedy walk dynamics**:
  `card_dart_eq_sum_degree`, `szegedyWalk_mulVec_apply_of_degree_fst_eq_one`,
  `exists_szegedyWalk_mulVec_apply_of_degree_fst_eq_two`,
  `szegedyWalk_mulVec_eq_or_neg_of_degree_le_two`,
  `szegedyWalk_pow_mulVec_arcInitialState_eq_or_neg_of_degree_le_two`,
  `norm_sq_szegedyWalk_pow_mulVec_arcInitialState_of_degree_le_two`, `arcObsProb_of_degree_le_two`.
- **Section 4, Proposition 4.1 — Arc search on cycle graphs $C_n$**:
  `cycleGraph_degree_of_three_le`, `card_dart_cycleGraph`,
  `szegedyWalk_singleArcSign_cycleGraph_pow_mulVec_arcInitialState`,
  `norm_sq_szegedyWalk_singleArcSign_cycleGraph_pow_mulVec_arcInitialState`,
  `arcObsProb_singleArcSign_cycleGraph`, `arcSuccessProb_singleArcSign_cycleGraph`.
- **Section 4, Proposition 4.2 — Arc search on path graphs $P_n$**:
  `pathGraph_degree_le_two`, `pathGraphDartEquiv`, `card_dart_pathGraph`,
  `szegedyWalk_singleArcSign_pathGraph_pow_mulVec_arcInitialState`,
  `norm_sq_szegedyWalk_singleArcSign_pathGraph_pow_mulVec_arcInitialState`,
  `arcObsProb_singleArcSign_pathGraph`, `arcSuccessProb_singleArcSign_pathGraph`.

## Source correspondence

- Section 4 (`main_02.tex:579–653`): Proposition 4.1 (`main_02.tex:584–620`) and Proposition 4.2
  (`main_02.tex:624–652`, Eq. (4.1) at `main_02.tex:639`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Finset Matrix SimpleGraph

/-! ### 1. Dart Cardinality and General Maximum-Degree-2 Szegedy Walk Dynamics -/

section DegreeLeTwo

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of symmetric arcs `Fintype.card G.Dart` of a finite simple graph `G` equals the sum
of all vertex degrees `∑ x : V, G.degree x`. -/
theorem card_dart_eq_sum_degree :
    Fintype.card G.Dart = ∑ x : V, G.degree x := by
  classical
  have h : (Finset.univ : Finset G.Dart).card =
      ∑ x ∈ (Finset.univ : Finset V),
        (Finset.univ.filter fun a : G.Dart ↦ a.fst = x).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := fun a : G.Dart ↦ a.fst) (s := Finset.univ) (t := Finset.univ)
      (fun a _ ↦ Finset.mem_univ a.fst)
  rw [Fintype.card, h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  convert card_dart_filter_fst_eq_degree G x

variable [DecidableEq V] {G}

/-- If the origin `w.fst` of an arc `w : G.Dart` has degree `1` and `σ w.symm * σ w.symm = 1`,
then `w.symm` is the unique arc with terminus `w.fst` and `(U_σ v)_w = v_{w^{-1}}`. -/
theorem szegedyWalk_mulVec_apply_of_degree_fst_eq_one
    {σ : G.Dart → ℝ} {w : G.Dart} (hdeg : G.degree w.fst = 1)
    (hσ : σ w.symm * σ w.symm = 1) (v : G.Dart → ℂ) :
    (szegedyWalk G σ *ᵥ v) w = v w.symm := by
  have hcard : (Finset.univ.filter fun z : G.Dart ↦ z.snd = w.fst).card = 1 := by
    rw [card_dart_filter_snd_eq_degree, hdeg]
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard
  have hmem : w.symm ∈ Finset.univ.filter (fun z : G.Dart ↦ z.snd = w.fst) := by simp
  have hsymm_eq : w.symm = z₀ := Finset.mem_singleton.mp (hz₀ ▸ hmem)
  have hfilt : (Finset.univ.filter fun z : G.Dart ↦ z.snd = w.fst) = {w.symm} := by
    rw [hsymm_eq, hz₀]
  rw [szegedyWalk_mulVec_apply]
  rw [Finset.sum_eq_single w.symm]
  · rw [szegedyWalk_apply]
    have hdeg_symm : G.degree w.symm.snd = 1 := hdeg
    have hsq : ((σ w.symm : ℂ) * (σ w.symm : ℂ)) = 1 := by exact_mod_cast hσ
    rw [hdeg_symm]
    simp only [dart_snd_symm, ↓reduceIte, Nat.cast_one, div_one, Dart.symm_symm]
    calc (2 * (σ w.symm : ℂ) * (σ w.symm : ℂ) - 1) * v w.symm
        = (2 * ((σ w.symm : ℂ) * (σ w.symm : ℂ)) - 1) * v w.symm := by ring
      _ = v w.symm := by rw [hsq]; ring
  · intro z _ hz
    have hz_not : z ∉ Finset.univ.filter (fun z : G.Dart ↦ z.snd = w.fst) := by
      rw [hfilt, Finset.mem_singleton]; exact hz
    have hsnd : w.fst ≠ z.snd := by
      intro h; exact hz_not (by simp [h.symm])
    have hne_symm : w ≠ z.symm := by
      intro h; exact hz (by simp [h])
    rw [szegedyWalk_apply]
    simp [hsnd, hne_symm]
  · intro h; exact absurd (Finset.mem_univ w.symm) h

/-- If the origin `w.fst` of an arc `w : G.Dart` has degree `2` and `σ w.symm * σ w.symm = 1`,
then the contribution of `w.symm` to `(U_σ v)_w` cancels and there exists an arc `w' ≠ w.symm`
with `w'.snd = w.fst` such that `(U_σ v)_w = σ(w^{-1}) σ(w') v_{w'}`. -/
theorem exists_szegedyWalk_mulVec_apply_of_degree_fst_eq_two
    {σ : G.Dart → ℝ} {w : G.Dart} (hdeg : G.degree w.fst = 2)
    (hσ : σ w.symm * σ w.symm = 1) (v : G.Dart → ℂ) :
    ∃ w' : G.Dart, w'.snd = w.fst ∧ w' ≠ w.symm ∧
      (szegedyWalk G σ *ᵥ v) w = ((σ w.symm * σ w' : ℝ) : ℂ) * v w' := by
  let F : Finset G.Dart := Finset.univ.filter fun z : G.Dart ↦ z.snd = w.fst
  have hmem : w.symm ∈ F := by simp [F]
  have hcard : F.card = 2 := by
    dsimp [F]; rw [card_dart_filter_snd_eq_degree, hdeg]
  have herase_card : (F.erase w.symm).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, hcard]
  obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp herase_card
  have hw'_mem : w' ∈ F.erase w.symm := by rw [hw']; exact Finset.mem_singleton_self w'
  have hw'_ne : w' ≠ w.symm := (Finset.mem_erase.mp hw'_mem).1
  have hw'_snd : w'.snd = w.fst := (Finset.mem_filter.mp (Finset.mem_erase.mp hw'_mem).2).2
  have hdeg_w' : G.degree w'.snd = 2 := by rw [hw'_snd, hdeg]
  refine ⟨w', hw'_snd, hw'_ne, ?_⟩
  rw [szegedyWalk_mulVec_apply]
  rw [Finset.sum_eq_single w']
  · rw [szegedyWalk_apply, hdeg_w']
    have hne_symm : w ≠ w'.symm := fun h ↦ hw'_ne (by simp [h])
    simp only [hw'_snd, ↓reduceIte, Nat.cast_ofNat, hne_symm, sub_zero,
      Complex.ofReal_mul]
    ring
  · intro z _ hzw'
    by_cases hzs : z = w.symm
    · subst hzs
      have hdeg_symm : G.degree w.symm.snd = 2 := hdeg
      rw [szegedyWalk_apply, hdeg_symm]
      have hsq : ((σ w.symm : ℂ) * (σ w.symm : ℂ)) = 1 := by exact_mod_cast hσ
      simp only [dart_snd_symm, ↓reduceIte, Nat.cast_ofNat, Dart.symm_symm]
      have hzero : (2 * (σ w.symm : ℂ) * (σ w.symm : ℂ)) / 2 - 1 = 0 := by
        calc (2 * (σ w.symm : ℂ) * (σ w.symm : ℂ)) / 2 - 1
            = (σ w.symm : ℂ) * (σ w.symm : ℂ) - 1 := by ring
          _ = 0 := by rw [hsq, sub_self]
      rw [hzero, zero_mul]
    · have hz_not_F : z ∉ F := by
        intro hzF
        have hz_erase : z ∈ F.erase w.symm := Finset.mem_erase.mpr ⟨hzs, hzF⟩
        rw [hw', Finset.mem_singleton] at hz_erase
        exact hzw' hz_erase
      have hsnd : w.fst ≠ z.snd := by
        intro h; exact hz_not_F (by simp [F, h.symm])
      have hne_symm : w ≠ z.symm := fun h ↦ hzs (by simp [h])
      rw [szegedyWalk_apply]
      simp [hsnd, hne_symm]
  · intro h; exact absurd (Finset.mem_univ w') h

/-- One step of the Szegedy walk `U_σ` on a graph of maximum degree at most `2` preserves the
property that every arc amplitude equals `± c`. -/
theorem szegedyWalk_mulVec_eq_or_neg_of_degree_le_two
    (hdeg : ∀ x : V, G.degree x ≤ 2) {σ : G.Dart → ℝ}
    (hσ : ∀ z : G.Dart, σ z = 1 ∨ σ z = -1) {v : G.Dart → ℂ} {c : ℂ}
    (hv : ∀ z : G.Dart, v z = c ∨ v z = -c) (w : G.Dart) :
    (szegedyWalk G σ *ᵥ v) w = c ∨ (szegedyWalk G σ *ᵥ v) w = -c := by
  have hpos : 0 < G.degree w.fst := degree_fst_pos w
  have hle : G.degree w.fst ≤ 2 := hdeg w.fst
  have hsq : σ w.symm * σ w.symm = 1 := by
    rcases hσ w.symm with h | h <;> simp [h]
  have h12 : G.degree w.fst = 1 ∨ G.degree w.fst = 2 := by omega
  rcases h12 with h1 | h2
  · rw [szegedyWalk_mulVec_apply_of_degree_fst_eq_one h1 hsq]
    exact hv w.symm
  · obtain ⟨w', _, _, hw'⟩ := exists_szegedyWalk_mulVec_apply_of_degree_fst_eq_two h2 hsq v
    rw [hw']
    rcases hσ w.symm with hs1 | hs1 <;> rcases hσ w' with hs2 | hs2 <;>
      rcases hv w' with hvw | hvw <;> simp [hs1, hs2, hvw]

/-- On any finite simple graph `G` with `∀ x : V, G.degree x ≤ 2` and any sign function
`σ : G.Dart → ℝ` taking values in `{1, -1}`, for every step `τ : ℕ` and every arc `w : G.Dart`,
the evolved state entry `((U_σ^τ) *ᵥ \mathbf{j})_w` is `± 1 / √|G.Dart|`. -/
theorem szegedyWalk_pow_mulVec_arcInitialState_eq_or_neg_of_degree_le_two
    (hdeg : ∀ x : V, G.degree x ≤ 2) {σ : G.Dart → ℝ}
    (hσ : ∀ z : G.Dart, σ z = 1 ∨ σ z = -1) (τ : ℕ) (w : G.Dart) :
    ((szegedyWalk G σ ^ τ) *ᵥ arcInitialState G) w =
        (1 : ℂ) / ((Real.sqrt (Fintype.card G.Dart) : ℝ) : ℂ) ∨
      ((szegedyWalk G σ ^ τ) *ᵥ arcInitialState G) w =
        -((1 : ℂ) / ((Real.sqrt (Fintype.card G.Dart) : ℝ) : ℂ)) := by
  induction τ generalizing w with
  | zero =>
    left
    simp [Matrix.one_mulVec]
  | succ τ ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact szegedyWalk_mulVec_eq_or_neg_of_degree_le_two hdeg hσ ih w

/-- On any finite simple graph `G` with `∀ x : V, G.degree x ≤ 2` and any `σ : G.Dart → ℝ` taking
values in `{1, -1}`, the squared norm `‖((U_σ^τ) *ᵥ \mathbf{j})_w‖^2` at every step `τ : ℕ` and
every arc `w : G.Dart` equals `1 / |G.Dart|`. -/
theorem norm_sq_szegedyWalk_pow_mulVec_arcInitialState_of_degree_le_two
    (hdeg : ∀ x : V, G.degree x ≤ 2) {σ : G.Dart → ℝ}
    (hσ : ∀ z : G.Dart, σ z = 1 ∨ σ z = -1) (τ : ℕ) (w : G.Dart) :
    ‖((szegedyWalk G σ ^ τ) *ᵥ arcInitialState G) w‖ ^ 2 =
      1 / (Fintype.card G.Dart : ℝ) := by
  have hcard_pos : (0 : ℝ) ≤ (Fintype.card G.Dart : ℝ) := Nat.cast_nonneg _
  rcases szegedyWalk_pow_mulVec_arcInitialState_eq_or_neg_of_degree_le_two hdeg hσ τ w with h | h
  · rw [h, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, one_pow, Real.sq_sqrt hcard_pos]
  · rw [h, norm_neg, norm_div, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt hcard_pos]

/-- On any finite simple graph `G` with `∀ x : V, G.degree x ≤ 2` and any `σ : G.Dart → ℝ` taking
values in `{1, -1}`, the observation probability `arcObsProb G σ τ w` is constant at
`1 / |G.Dart|`. -/
theorem arcObsProb_of_degree_le_two
    (hdeg : ∀ x : V, G.degree x ≤ 2) {σ : G.Dart → ℝ}
    (hσ : ∀ z : G.Dart, σ z = 1 ∨ σ z = -1) (τ : ℕ) (w : G.Dart) :
    arcObsProb G σ τ w = 1 / (Fintype.card G.Dart : ℝ) := by
  rw [arcObsProb_def]
  exact norm_sq_szegedyWalk_pow_mulVec_arcInitialState_of_degree_le_two hdeg hσ τ w

end DegreeLeTwo

/-! ### 2. Section 4, Proposition 4.1 — Arc Search on Cycle Graphs $C_n$ -/

section CycleGraphSearch

/-- Every vertex of the cycle graph `cycleGraph n` with `3 ≤ n` has degree `2`. -/
theorem cycleGraph_degree_of_three_le {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).degree x = 2 := by
  match n with
  | 0 | 1 | 2 => omega
  | _ + 3 => exact cycleGraph_degree_three_le

private lemma cycleGraph_degree_le_two_of_three_le {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (cycleGraph n).degree x ≤ 2 := by
  rw [cycleGraph_degree_of_three_le hn]

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has `2 * n` symmetric arcs. -/
theorem card_dart_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (cycleGraph n).Dart = 2 * n := by
  rw [card_dart_eq_sum_degree]
  simp [cycleGraph_degree_of_three_le hn, mul_comm]

/-- On the cycle graph `cycleGraph n` (`3 ≤ n`), for any marked arc `a : (cycleGraph n).Dart`,
any step `τ : ℕ`, and any arc `w : (cycleGraph n).Dart`, the evolved state amplitude satisfies
`(U_{σ_a}^τ \mathbf{j})_w = ± 1 / √(2n)`. -/
theorem szegedyWalk_singleArcSign_cycleGraph_pow_mulVec_arcInitialState
    {n : ℕ} (hn : 3 ≤ n) (a : (cycleGraph n).Dart) (τ : ℕ) (w : (cycleGraph n).Dart) :
    ((szegedyWalk (cycleGraph n) (singleArcSign (cycleGraph n) a) ^ τ) *ᵥ
        arcInitialState (cycleGraph n)) w =
        (1 : ℂ) / ((Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ) ∨
      ((szegedyWalk (cycleGraph n) (singleArcSign (cycleGraph n) a) ^ τ) *ᵥ
        arcInitialState (cycleGraph n)) w =
        -((1 : ℂ) / ((Real.sqrt (2 * (n : ℝ)) : ℝ) : ℂ)) := by
  have h := szegedyWalk_pow_mulVec_arcInitialState_eq_or_neg_of_degree_le_two
    (cycleGraph_degree_le_two_of_three_le hn)
    ((isArcSign_iff (cycleGraph n) _).mp (isArcSign_singleArcSign (cycleGraph n) a)).1 τ w
  rw [card_dart_cycleGraph hn, Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

/-- On the cycle graph `cycleGraph n` (`3 ≤ n`), for any marked arc `a : (cycleGraph n).Dart` and
any step `τ : ℕ`, the success probability `‖(U_{σ_a}^τ \mathbf{j})_a‖^2` equals `1 / (2n)`,
independently of `τ`. -/
theorem norm_sq_szegedyWalk_singleArcSign_cycleGraph_pow_mulVec_arcInitialState
    {n : ℕ} (hn : 3 ≤ n) (a : (cycleGraph n).Dart) (τ : ℕ) :
    ‖((szegedyWalk (cycleGraph n) (singleArcSign (cycleGraph n) a) ^ τ) *ᵥ
        arcInitialState (cycleGraph n)) a‖ ^ 2 =
      1 / (2 * (n : ℝ)) := by
  have h := norm_sq_szegedyWalk_pow_mulVec_arcInitialState_of_degree_le_two
    (cycleGraph_degree_le_two_of_three_le hn)
    ((isArcSign_iff (cycleGraph n) _).mp (isArcSign_singleArcSign (cycleGraph n) a)).1 τ a
  rwa [card_dart_cycleGraph hn, Nat.cast_mul, Nat.cast_ofNat] at h

/-- On the cycle graph `cycleGraph n` (`3 ≤ n`), the observation probability of any arc `w` under
`U_{σ_a}^τ` equals `1 / (2n)` for all `τ : ℕ`. -/
theorem arcObsProb_singleArcSign_cycleGraph
    {n : ℕ} (hn : 3 ≤ n) (a : (cycleGraph n).Dart) (τ : ℕ) (w : (cycleGraph n).Dart) :
    arcObsProb (cycleGraph n) (singleArcSign (cycleGraph n) a) τ w = 1 / (2 * (n : ℝ)) := by
  rw [arcObsProb_of_degree_le_two (cycleGraph_degree_le_two_of_three_le hn)
    ((isArcSign_iff (cycleGraph n) _).mp (isArcSign_singleArcSign (cycleGraph n) a)).1 τ w,
    card_dart_cycleGraph hn, Nat.cast_mul, Nat.cast_ofNat]

/-- On the cycle graph `cycleGraph n` (`3 ≤ n`), the total success probability
`arcSuccessProb (cycleGraph n) (singleArcSign (cycleGraph n) a) τ` equals `1 / (2n)` for all
`τ : ℕ`. -/
theorem arcSuccessProb_singleArcSign_cycleGraph
    {n : ℕ} (hn : 3 ≤ n) (a : (cycleGraph n).Dart) (τ : ℕ) :
    arcSuccessProb (cycleGraph n) (singleArcSign (cycleGraph n) a) τ = 1 / (2 * (n : ℝ)) := by
  rw [arcSuccessProb_singleArcSign, arcObsProb_singleArcSign_cycleGraph hn]

end CycleGraphSearch

/-! ### 3. Section 4, Proposition 4.2 — Arc Search on Path Graphs $P_n$ -/

section PathGraphSearch

/-- Every vertex of the path graph `pathGraph n` has degree at most `2`. -/
theorem pathGraph_degree_le_two {n : ℕ} (x : Fin n) :
    (pathGraph n).degree x ≤ 2 := by
  match n with
  | 0 => exact x.elim0
  | 1 | 2 =>
    have h := (pathGraph _).degree_lt_card_verts x
    simp only [Fintype.card_fin] at h
    omega
  | _ + 3 =>
    have hle : (pathGraph (_ + 3)).degree x ≤ (cycleGraph (_ + 3)).degree x := by
      refine Finset.card_le_card fun y hy ↦ ?_
      rw [mem_neighborFinset] at hy ⊢
      exact pathGraph_le_cycleGraph hy
    rw [cycleGraph_degree_three_le] at hle
    exact hle

/-- Explicit equivalence between the symmetric arcs `(pathGraph (m + 1)).Dart` of the path graph on
`m + 1` vertices and `Bool × Fin m`, sending each arc `d` to its orientation flag
`decide (d.fst.val < d.snd.val)` and its smaller endpoint index `min d.fst.val d.snd.val`. -/
@[nolint defsWithUnderscore]
def pathGraphDartEquiv (m : ℕ) : (pathGraph (m + 1)).Dart ≃ Bool × Fin m where
  toFun d :=
    (decide (d.fst.val < d.snd.val),
      ⟨min d.fst.val d.snd.val, by
        have hadj := pathGraph_adj.mp d.adj
        have h1 := d.fst.isLt
        have h2 := d.snd.isLt
        omega⟩)
  invFun p :=
    match p.1 with
    | true =>
      ⟨(⟨p.2.val, by omega⟩, ⟨p.2.val + 1, by omega⟩), by simp [pathGraph_adj]⟩
    | false =>
      ⟨(⟨p.2.val + 1, by omega⟩, ⟨p.2.val, by omega⟩), by simp [pathGraph_adj]⟩
  left_inv d := by
    have hadj := pathGraph_adj.mp d.adj
    rcases hadj with h | h
    · have hlt : decide (d.fst.val < d.snd.val) = true := decide_eq_true (by omega)
      refine Dart.ext _ _ (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        { dsimp; rw [hlt]; dsimp; omega }
    · have hnot : decide (d.fst.val < d.snd.val) = false := decide_eq_false (by omega)
      refine Dart.ext _ _ (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        { dsimp; rw [hnot]; dsimp; omega }
  right_inv := fun ⟨b, i⟩ ↦ by
    cases b
    · have hnot : ¬(i.val + 1 < i.val) := by omega
      ext
      · dsimp; exact decide_eq_false hnot
      · dsimp; omega
    · have hlt : i.val < i.val + 1 := by omega
      ext
      · dsimp; exact decide_eq_true hlt
      · dsimp; omega

/-- For `n : ℕ`, the path graph `pathGraph n` has `2 * n - 2` symmetric arcs. -/
theorem card_dart_pathGraph (n : ℕ) :
    Fintype.card (pathGraph n).Dart = 2 * n - 2 := by
  match n with
  | 0 =>
    have : IsEmpty (pathGraph 0).Dart := ⟨fun d ↦ d.fst.elim0⟩
    exact Fintype.card_eq_zero
  | m + 1 =>
    rw [Fintype.card_congr (pathGraphDartEquiv m), Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    omega

private lemma two_le_of_pathGraph_dart {n : ℕ} (a : (pathGraph n).Dart) : 2 ≤ n := by
  have hadj := pathGraph_adj.mp a.adj
  have h1 := a.fst.isLt
  have h2 := a.snd.isLt
  omega

/-- On the path graph `pathGraph n`, for any marked arc `a : (pathGraph n).Dart`, any step `τ : ℕ`,
and any arc `w : (pathGraph n).Dart`, the evolved state amplitude satisfies
`(U_{σ_a}^τ \mathbf{j})_w = ± 1 / √(2n - 2)`. -/
theorem szegedyWalk_singleArcSign_pathGraph_pow_mulVec_arcInitialState
    {n : ℕ} (a : (pathGraph n).Dart) (τ : ℕ) (w : (pathGraph n).Dart) :
    ((szegedyWalk (pathGraph n) (singleArcSign (pathGraph n) a) ^ τ) *ᵥ
        arcInitialState (pathGraph n)) w =
        (1 : ℂ) / ((Real.sqrt (2 * (n : ℝ) - 2) : ℝ) : ℂ) ∨
      ((szegedyWalk (pathGraph n) (singleArcSign (pathGraph n) a) ^ τ) *ᵥ
        arcInitialState (pathGraph n)) w =
        -((1 : ℂ) / ((Real.sqrt (2 * (n : ℝ) - 2) : ℝ) : ℂ)) := by
  have hn : 2 ≤ n := two_le_of_pathGraph_dart a
  have h := szegedyWalk_pow_mulVec_arcInitialState_eq_or_neg_of_degree_le_two
    pathGraph_degree_le_two
    ((isArcSign_iff (pathGraph n) _).mp (isArcSign_singleArcSign (pathGraph n) a)).1 τ w
  have hcast : ((Fintype.card (pathGraph n).Dart : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [card_dart_pathGraph n, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  rwa [hcast] at h

/-- On the path graph `pathGraph n`, for any marked arc `a : (pathGraph n).Dart` and any step
`τ : ℕ`, the success probability `‖(U_{σ_a}^τ \mathbf{j})_a‖^2` equals `1 / (2n - 2)`,
independently of `τ`. -/
theorem norm_sq_szegedyWalk_singleArcSign_pathGraph_pow_mulVec_arcInitialState
    {n : ℕ} (a : (pathGraph n).Dart) (τ : ℕ) :
    ‖((szegedyWalk (pathGraph n) (singleArcSign (pathGraph n) a) ^ τ) *ᵥ
        arcInitialState (pathGraph n)) a‖ ^ 2 =
      1 / (2 * (n : ℝ) - 2) := by
  have hn : 2 ≤ n := two_le_of_pathGraph_dart a
  have h := norm_sq_szegedyWalk_pow_mulVec_arcInitialState_of_degree_le_two
    pathGraph_degree_le_two
    ((isArcSign_iff (pathGraph n) _).mp (isArcSign_singleArcSign (pathGraph n) a)).1 τ a
  have hcast : ((Fintype.card (pathGraph n).Dart : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [card_dart_pathGraph n, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  rwa [hcast] at h

/-- On the path graph `pathGraph n`, the observation probability of any arc `w` under `U_{σ_a}^τ`
equals `1 / (2n - 2)` for all `τ : ℕ`. -/
theorem arcObsProb_singleArcSign_pathGraph
    {n : ℕ} (a : (pathGraph n).Dart) (τ : ℕ) (w : (pathGraph n).Dart) :
    arcObsProb (pathGraph n) (singleArcSign (pathGraph n) a) τ w = 1 / (2 * (n : ℝ) - 2) := by
  have hn : 2 ≤ n := two_le_of_pathGraph_dart a
  rw [arcObsProb_of_degree_le_two pathGraph_degree_le_two
    ((isArcSign_iff (pathGraph n) _).mp (isArcSign_singleArcSign (pathGraph n) a)).1 τ w]
  have hcast : ((Fintype.card (pathGraph n).Dart : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [card_dart_pathGraph n, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast]

/-- On the path graph `pathGraph n`, the total success probability
`arcSuccessProb (pathGraph n) (singleArcSign (pathGraph n) a) τ` equals `1 / (2n - 2)` for all
`τ : ℕ`. -/
theorem arcSuccessProb_singleArcSign_pathGraph
    {n : ℕ} (a : (pathGraph n).Dart) (τ : ℕ) :
    arcSuccessProb (pathGraph n) (singleArcSign (pathGraph n) a) τ = 1 / (2 * (n : ℝ) - 2) := by
  rw [arcSuccessProb_singleArcSign, arcObsProb_singleArcSign_pathGraph]

end PathGraphSearch

end Papers.arxiv_2604_19134
