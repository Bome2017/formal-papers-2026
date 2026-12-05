module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.RandomExposure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Rounds 2 and 3 Random Exposure Bounds on the Auxiliary Blow-Up

This module formalizes Rounds 2 and 3 of the three-round random exposure proof on the auxiliary
$(k, k-1)$-system $R$ (`auxHypergraph`) from Section 3.1 of Ayush Basu, Daniel Dobak,
Vojtěch Rödl, and Marcelo Sales, *"On Ramsey numbers of Steiner systems"* (`arXiv:2603.06799`):

- Round 2 slices $W_J \subseteq V_J$ ($J \in \{2, \ldots, n\}^{(k-1)}$), the Round 2 goodness
  event `IsRound2GoodΨ` on the remaining intervals $X_I^2$ and $X_\star^2$, and its conditional
  concentration bound (`round2_bad_card_le`).
- Consistent transversal counting and averaging (`card_round3ZTilde_ge`), deterministic
  construction of an ordered copy of a member of $\mathcal{G}_I^{(k)}(n)$
  (`isGoodBijection_of_inter_nonempty`), and the conditional Round 3 failure bound
  (`round3_bad_card_le`).

## Main declarations

- `Papers.«arxiv-2603.06799».IsRound2GoodΨ`: Round 2 concentration event for the auxiliary
  slices $W_J$ inside $X_I^2$ and $X_\star^2$.
- `Papers.«arxiv-2603.06799».round2_bad_card_le`: conditional upper bound on bijections
  extending a Round 1 good injection $f_1$ that fail Round 2.
- `Papers.«arxiv-2603.06799».round3_bad_card_le`: conditional upper bound on bijections
  extending a Round 1 good injection $f_1$ that satisfy Round 2 yet fail `IsGoodBijection`.

## Source correspondence

- `ramsey_steiner.tex`, lines 3116–3216: Round 2, Round 3, consistent transversals, and
  completion of the copy of a member of $\mathcal{G}_I^{(k)}(n)$.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section Rounds2And3

/-- Local decidable equality on `AuxVertex k n I` derived from finite-domain function equality. -/
local instance instDecidableEqAuxVertexRounds (k n : ℕ) (I : Finset ℕ) :
    DecidableEq (AuxVertex k n I) :=
  @instDecidableEqSum _ _
    (@Sigma.instDecidableEqSigma _ _ inferInstance fun _ ↦ Fintype.decidablePiFintype)
    inferInstance

/-! ### Arithmetic helpers for Rounds 2 and 3 -/

private lemma two_mul_choose_le_pow {k n : ℕ} (hk : 3 ≤ k) :
    2 * (n - 1).choose (k - 1) ≤ n ^ (k - 1) := by
  have h2 : 2 ≤ (k - 1).factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ (k - 1).factorial := Nat.factorial_le (by omega)
  calc
    2 * (n - 1).choose (k - 1) ≤ (k - 1).factorial * (n - 1).choose (k - 1) :=
      Nat.mul_le_mul_right _ h2
    _ = (n - 1).descFactorial (k - 1) :=
      (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ (n - 1) ^ (k - 1) := Nat.descFactorial_le_pow _ _
    _ ≤ n ^ (k - 1) := Nat.pow_le_pow_left (Nat.sub_le _ _) _

private lemma auxN_ge_64_mul_pow_mul_auxM_mul_n {k n : ℕ} (hk : 3 ≤ k) (hn : 64 ≤ n) :
    64 * n ^ k * (auxM k n * n) ≤ auxN k n := by
  refine le_trans ?_ (auxM_sq_le_auxN hk (by omega))
  rw [auxM_def]
  have hpow : (n ^ (k + 3)) ^ 2 = n ^ 2 * (n ^ k * (n ^ (k + 3) * n)) := by
    rw [← pow_mul]
    have h1 : n ^ k * (n ^ (k + 3) * n) = n ^ (2 * k + 4) := by
      have : n ^ (k + 3) * n = n ^ (k + 4) := (pow_succ n (k + 3)).symm
      rw [this, ← pow_add]
      congr 1; omega
    rw [h1, ← pow_add]
    congr 1; omega
  rw [hpow, mul_assoc]
  have h64 : 64 ≤ n ^ 2 := by
    calc 64 ≤ 64 ^ 2 := by norm_num
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  exact Nat.mul_le_mul_right _ h64

private lemma pow_sq_mul_le_256_mul_auxT_pow {k n : ℕ} (hk : 3 ≤ k) (hn : 16 ≤ n) :
    n ^ 2 * (n ^ 2) ^ (k - 1) ≤ 256 * auxT n ^ (k - 1) := by
  have h16 : n ^ 3 ≤ 16 * auxT n := by
    rw [auxT_def]
    have hdiv := Nat.div_add_mod (n ^ 3) 8
    have hmod := Nat.mod_lt (n ^ 3) (by omega : 0 < 8)
    have hn3 : 16 ≤ n ^ 3 := by
      calc 16 ≤ 16 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  have hsq : n ^ 2 * (n ^ 2) ^ 2 ≤ 256 * auxT n ^ 2 := by
    have h1 : n ^ 2 * (n ^ 2) ^ 2 = (n ^ 3) ^ 2 := by ring
    have h2 : (16 * auxT n) ^ 2 = 256 * auxT n ^ 2 := by ring
    rw [h1, ← h2]
    exact Nat.pow_le_pow_left h16 2
  have ht_ge : n ^ 2 ≤ auxT n := by
    rw [auxT_def, Nat.le_div_iff_mul_le (by omega)]
    calc n ^ 2 * 8 ≤ n ^ 2 * n := Nat.mul_le_mul_left _ (by omega)
      _ = n ^ 3 := by rw [← pow_succ]
  have hrem : (n ^ 2) ^ (k - 3) ≤ auxT n ^ (k - 3) := Nat.pow_le_pow_left ht_ge (k - 3)
  have hk_split : k - 1 = 2 + (k - 3) := by omega
  rw [hk_split, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul hsq hrem

private lemma auxT_pos {n : ℕ} (hn : 2 ≤ n) : 0 < auxT n := by
  rw [auxT_def, Nat.div_pos_iff]
  refine ⟨by omega, ?_⟩
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3

/-! ### Round 2 slices $W_i$, $W_J$, and concentration bound -/

private def baseSubVert {k n : ℕ} {I : Finset ℕ}
    (i : ↥(Finset.Icc 1 n)) (c : Fin (auxM k n)) : ↥(auxVertBaseAll k n I) :=
  ⟨Sum.inr (i, c), mem_auxVertBaseAll_iff.mpr ⟨i, c, rfl⟩⟩

private def candCoord {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)) (i : ↥(Finset.Icc 1 n)) :
    Finset (Fin (auxM k n)) :=
  Finset.univ.filter fun c : Fin (auxM k n) ↦ f₁ (baseSubVert i c) ∈ partXBase k n i

private lemma auxT_le_card_candCoord {k n : ℕ} {I : Finset ℕ}
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    (i : ↥(Finset.Icc 1 n)) : auxT n ≤ #(candCoord f₁ i) := by
  refine (isRound1Good_iff.mp hf₁ i).trans_eq ?_
  refine Finset.card_bij (fun (v : ↥(auxVertBaseAll k n I)) hv ↦
    (mem_auxVertPartBase_iff.mp (Finset.mem_filter.mp hv).2.1).choose) ?_ ?_ ?_
  · intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hvB, hvX⟩
    have hc := (mem_auxVertPartBase_iff.mp hvB).choose_spec
    have hvEq : baseSubVert i (mem_auxVertPartBase_iff.mp hvB).choose = v :=
      Subtype.ext hc.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvEq.symm ▸ hvX⟩
  · intro v₁ hv₁ v₂ hv₂ hEq
    have hc₁ := (mem_auxVertPartBase_iff.mp (Finset.mem_filter.mp hv₁).2.1).choose_spec
    have hc₂ := (mem_auxVertPartBase_iff.mp (Finset.mem_filter.mp hv₂).2.1).choose_spec
    exact Subtype.ext (hc₁.trans ((congrArg (fun c ↦ Sum.inr (i, c)) hEq).trans hc₂.symm))
  · intro c hc
    have hcX := (Finset.mem_filter.mp hc).2
    have hbB : (baseSubVert (k := k) (I := I) i c).1 ∈ auxVertPartBase (k := k) (I := I) i :=
      mem_auxVertPartBase_iff.mpr ⟨c, rfl⟩
    refine ⟨baseSubVert i c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB, hcX⟩, ?_⟩
    have hspec := (mem_auxVertPartBase_iff.mp hbB).choose_spec
    exact (Prod.mk.inj (Sum.inr.inj hspec)).2.symm

private noncomputable def round2Coord {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)) (i : ↥(Finset.Icc 1 n)) :
    Finset (Fin (auxM k n)) :=
  if h : auxT n ≤ #(candCoord f₁ i) then (Finset.exists_subset_card_eq h).choose else ∅

private lemma round2Coord_mem_partXBase {k n : ℕ} {I : Finset ℕ}
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    {i : ↥(Finset.Icc 1 n)} {c : Fin (auxM k n)} (hc : c ∈ round2Coord f₁ i) :
    f₁ (baseSubVert i c) ∈ partXBase k n i := by
  have h := auxT_le_card_candCoord hf₁ i
  simp only [round2Coord, h, ↓reduceDIte] at hc
  exact (Finset.mem_filter.mp ((Finset.exists_subset_card_eq h).choose_spec.1 hc)).2

private lemma card_round2Coord {k n : ℕ} {I : Finset ℕ}
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    (i : ↥(Finset.Icc 1 n)) : #(round2Coord f₁ i) = auxT n := by
  have h := auxT_le_card_candCoord hf₁ i
  simp only [round2Coord, h, ↓reduceDIte]
  exact (Finset.exists_subset_card_eq h).choose_spec.2

private def otherElemToIcc {k n : ℕ}
    (J : ↥((Finset.Icc 2 n).powersetCard (k - 1))) (j : ↥J.1) : ↥(Finset.Icc 1 n) :=
  ⟨j.1, Finset.Icc_subset_Icc_left (by decide) ((Finset.mem_powersetCard.mp J.2).1 j.2)⟩

private noncomputable def round2WJ {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n))
    (J : ↥((Finset.Icc 2 n).powersetCard (k - 1))) : Finset (AuxVertex k n I) :=
  (Fintype.piFinset fun j : ↥J.1 ↦ round2Coord f₁ (otherElemToIcc J j)).map
    ⟨fun z : (↥J.1 → Fin (auxM k n)) ↦
      Sum.inl ⟨⟨J.1, mem_omegaSet_iff.mpr (Or.inr J.2)⟩, z⟩,
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩

private lemma card_round2WJ {k n : ℕ} {I : Finset ℕ}
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    (J : ↥((Finset.Icc 2 n).powersetCard (k - 1))) :
    #(round2WJ f₁ J) = auxT n ^ (k - 1) := by
  rw [round2WJ, Finset.card_map, Fintype.card_piFinset]
  simp_rw [card_round2Coord hf₁]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    (Finset.mem_powersetCard.mp J.2).2]

private lemma disjoint_baseAll_round2WJ {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n))
    (J : ↥((Finset.Icc 2 n).powersetCard (k - 1))) :
    Disjoint (auxVertBaseAll k n I) (round2WJ f₁ J) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases mem_auxVertBaseAll_iff.mp hv₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_map.mp hv₂ with ⟨_, _, hEq⟩
  cases hEq

private def partXI2 {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)) : Finset (Fin (auxN k n)) :=
  partXI k n \ Finset.univ.map f₁

private def partXStar2 {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)) : Finset (Fin (auxN k n)) :=
  partXStar k n \ Finset.univ.map f₁

/-- Round 2 concentration event $\mathcal{E}_2$ on a bijection $\psi$ extending $f_1$: for every
$J \in \{2, \ldots, n\}^{(k-1)}$, at most $3 t^{k-1} / (4 n^{k-1})$ vertices of $W_J$ land in
$X_I^2$ and at least $(1 - 1 / n^{k-1}) t^{k-1}$ vertices of $W_J$ land in $X_\star^2$. -/
def IsRound2GoodΨ {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n))
    (ψ : AuxVertex k n I ≃ Fin (auxN k n)) : Prop :=
  ∀ J : ↥((Finset.Icc 2 n).powersetCard (k - 1)),
    (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXI2 f₁) : ℝ) ≤
      3 * (auxT n ^ (k - 1) : ℝ) / (4 * (n : ℝ) ^ (k - 1)) ∧
    (1 - 1 / (n : ℝ) ^ (k - 1)) * (auxT n ^ (k - 1) : ℝ) ≤
      (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXStar2 f₁) : ℝ)

/-- Conditional Round 2 failure bound: for every Round 1 good injection $f_1$, at most a
$n^{k-1} \exp(-n^2 / 8192)$ fraction of bijections extending $f_1$ fail `IsRound2GoodΨ`. -/
theorem round2_bad_card_le {k n : ℕ} {I : Finset ℕ} (hk : 3 ≤ k) (hn : 64 ≤ n)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦ ¬ IsRound2GoodΨ f₁ ψ] :
    (#((extBij (auxVertBaseAll k n I) f₁).filter fun ψ ↦ ¬ IsRound2GoodΨ f₁ ψ) : ℝ) ≤
      (n : ℝ) ^ (k - 1) * Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) *
        (#(extBij (auxVertBaseAll k n I) f₁) : ℝ) := by
  classical
  let E₁ := auxVertBaseAll k n I
  have hcardV : Fintype.card (AuxVertex k n I) = auxN k n := card_auxVertex (by omega) hI h1
  have hext_pos : (0 : ℝ) < #(extBij E₁ f₁) := Nat.cast_pos.mpr (card_extBij_pos hcardV E₁ f₁)
  have hE₁_card : #E₁ = auxM k n * n := card_auxVertBaseAll (by omega) I
  set N₁ : ℕ := auxN k n - #E₁
  have hN₁_eq : N₁ = auxM k n ^ (k - 1) * ((n - 1).choose (k - 1) + 1) := by
    dsimp [N₁]; rw [hE₁_card, auxN_def, Nat.add_sub_cancel_left]
  have h64 : 64 * n ^ k * (auxM k n * n) ≤ auxN k n :=
    auxN_ge_64_mul_pow_mul_auxM_mul_n hk hn
  have hnk_ge1 : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
  have h4mn_le : 4 * (auxM k n * n) ≤ auxN k n := by
    calc 4 * (auxM k n * n) ≤ 64 * 1 * (auxM k n * n) := by omega
      _ ≤ 64 * n ^ k * (auxM k n * n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hnk_ge1)
      _ ≤ auxN k n := h64
  have hN₁_ge : (3 / 4 : ℝ) * (auxN k n : ℝ) ≤ (N₁ : ℝ) := by
    have hnat : 3 * auxN k n ≤ 4 * N₁ := by dsimp [N₁]; rw [hE₁_card]; omega
    have hcast : (3 : ℝ) * (auxN k n : ℝ) ≤ 4 * (N₁ : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_pos : 0 < auxM k n := auxM_pos (by omega)
  have hN_pos : (0 : ℝ) < auxN k n := by
    have : 0 < auxM k n * n := Nat.mul_pos hm_pos (by omega)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le this (by omega))
  have hN₁_pos : (0 : ℝ) < N₁ := by linarith
  set T : ℕ := auxT n ^ (k - 1)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pow_pos (auxT_pos (by omega)))
  have hT_le_N₁ : T ≤ N₁ := by
    rw [hN₁_eq]
    have ht_le_m : auxT n ≤ auxM k n := by
      rw [auxT_def, auxM_def]
      exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.pow_le_pow_left ht_le_m _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hnkm1_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
  have hpow256 : (n : ℝ) ^ 2 * ((n : ℝ) ^ (k - 1)) ^ 2 ≤ 256 * (T : ℝ) := by
    have h1 : (n ^ (k - 1)) ^ 2 = (n ^ 2) ^ (k - 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hnat : n ^ 2 * (n ^ (k - 1)) ^ 2 ≤ 256 * T := by
      rw [h1]; exact pow_sq_mul_le_256_mul_auxT_pow hk (by omega)
    exact_mod_cast hnat
  have hpow256_single : (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) ≤ 256 * (T : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
      exact_mod_cast Nat.one_le_pow (k - 1) n (by omega)
    nlinarith
  have hXI2_sub : partXI2 f₁ ⊆ Finset.univ \ Finset.univ.map f₁ :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
  have hXStar2_sub : partXStar2 f₁ ⊆ Finset.univ \ Finset.univ.map f₁ :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
  have hK₁_le_N₁ : #(partXI2 f₁) ≤ N₁ := by
    refine (Finset.card_le_card hXI2_sub).trans_eq ?_
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hK₂_le_N₁ : #(partXStar2 f₁) ≤ N₁ := by
    refine (Finset.card_le_card hXStar2_sub).trans_eq ?_
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hper_J_up : ∀ J : ↥((Finset.Icc 2 n).powersetCard (k - 1)),
      (#((extBij E₁ f₁).filter fun ψ ↦
          3 * (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) <
            (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXI2 f₁) : ℝ)) : ℝ) ≤
        Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) * (#(extBij E₁ f₁) : ℝ) := by
    intro J
    rw [← div_le_iff₀ hext_pos]
    have hhyp := card_filter_extBij_inter_eq_hypergeometric hcardV E₁ (round2WJ f₁ J)
      (disjoint_baseAll_round2WJ f₁ J) f₁ (partXI2 f₁) hXI2_sub
      {j : ℕ | 3 * (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) < (j : ℝ)}
    rw [card_round2WJ hf₁ J] at hhyp
    simp only [Set.mem_ofPred_eq] at hhyp
    rw [hhyp]
    set μ : ℝ := (T : ℝ) * (#(partXI2 f₁) : ℝ) / (N₁ : ℝ)
    have hK₁_ub : 4 * (n : ℝ) ^ (k - 1) * (#(partXI2 f₁) : ℝ) ≤ (auxN k n : ℝ) := by
      have hle1 : #(partXI2 f₁) ≤ sizeXI k n :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq (card_partXI k n)
      have hle2 : 4 * n ^ (k - 1) * #(partXI2 f₁) ≤ auxN k n :=
        (Nat.mul_le_mul_left _ hle1).trans (by rw [sizeXI_def]; exact Nat.mul_div_le _ _)
      exact_mod_cast hle2
    have hμ_ub : μ ≤ (T : ℝ) / (2 * (n : ℝ) ^ (k - 1)) := by
      dsimp [μ]
      rw [div_le_div_iff₀ hN₁_pos (by positivity)]
      have h1 : 2 * (n : ℝ) ^ (k - 1) * (#(partXI2 f₁) : ℝ) ≤ (N₁ : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hT_pos.le
      linarith
    set L : ℝ := 3 * (T : ℝ) / (4 * (n : ℝ) ^ (k - 1))
    set s : ℝ := L - μ
    have hs_lb : (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) ≤ s := by
      have hLsub : L - (T : ℝ) / (2 * (n : ℝ) ^ (k - 1)) =
          (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) := by
        dsimp [L]; ring
      dsimp [s]
      linarith
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lb
    have hset : {j : ℕ | L < (j : ℝ)} = {j : ℕ | μ + s < (j : ℝ)} := by
      ext j; simp [s]
    rw [hset]
    refine (thm_chernoff_upper hK₁_le_N₁ hT_le_N₁ hs_pos.le).trans (Real.exp_le_exp.mpr ?_)
    change -s ^ 2 / (2 * μ + 2 * s / 3) ≤ -((1 / 8192 : ℝ) * (n : ℝ) ^ 2)
    have hμ_nn : 0 ≤ μ := by dsimp [μ]; positivity
    have hden_pos : 0 < 2 * μ + 2 * s / 3 := by linarith
    have hden_ub : 2 * μ + 2 * s / 3 ≤ 2 * (T : ℝ) / (n : ℝ) ^ (k - 1) := by
      have hid : 2 * μ + 2 * s / 3 = (4 / 3 : ℝ) * μ + (2 / 3 : ℝ) * L := by dsimp [s]; ring
      rw [hid]
      have hL_eq : (2 / 3 : ℝ) * L = (1 / 2 : ℝ) * ((T : ℝ) / (n : ℝ) ^ (k - 1)) := by
        dsimp [L]; ring
      have hμ_part : (4 / 3 : ℝ) * μ ≤ (2 / 3 : ℝ) * ((T : ℝ) / (n : ℝ) ^ (k - 1)) := by
        have : (T : ℝ) / (2 * (n : ℝ) ^ (k - 1)) =
            (1 / 2 : ℝ) * ((T : ℝ) / (n : ℝ) ^ (k - 1)) := by ring
        linarith
      have hTratio_nn : 0 ≤ (T : ℝ) / (n : ℝ) ^ (k - 1) := by positivity
      have h2eq : 2 * (T : ℝ) / (n : ℝ) ^ (k - 1) = 2 * ((T : ℝ) / (n : ℝ) ^ (k - 1)) := by ring
      linarith
    rw [div_le_iff₀ hden_pos]
    have hsq : ((T : ℝ) / (4 * (n : ℝ) ^ (k - 1))) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_lb 2
    have hmul_den : ((1 / 8192 : ℝ) * (n : ℝ) ^ 2) * (2 * μ + 2 * s / 3) ≤
        ((1 / 8192 : ℝ) * (n : ℝ) ^ 2) * (2 * (T : ℝ) / (n : ℝ) ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left hden_ub (by positivity)
    have hkey : ((1 / 8192 : ℝ) * (n : ℝ) ^ 2) * (2 * (T : ℝ) / (n : ℝ) ^ (k - 1)) ≤
        ((T : ℝ) / (4 * (n : ℝ) ^ (k - 1))) ^ 2 := by
      have hpos_sq : (0 : ℝ) < 16 * ((n : ℝ) ^ (k - 1)) ^ 2 := by positivity
      rw [← mul_le_mul_iff_right₀ hpos_sq]
      have hlhs : (16 * ((n : ℝ) ^ (k - 1)) ^ 2) *
          (((1 / 8192 : ℝ) * (n : ℝ) ^ 2) * (2 * (T : ℝ) / (n : ℝ) ^ (k - 1))) =
          (1 / 256 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) * (T : ℝ) := by
        field_simp; ring
      have hrhs : (16 * ((n : ℝ) ^ (k - 1)) ^ 2) * ((T : ℝ) / (4 * (n : ℝ) ^ (k - 1))) ^ 2 =
          (T : ℝ) * (T : ℝ) := by
        field_simp; ring
      rw [hlhs, hrhs]
      have hstep : (1 / 256 : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (k - 1)) ≤ (T : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right hstep hT_pos.le
    linarith
  have hper_J_low : ∀ J : ↥((Finset.Icc 2 n).powersetCard (k - 1)),
      (#((extBij E₁ f₁).filter fun ψ ↦
          (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXStar2 f₁) : ℝ) <
            (1 - 1 / (n : ℝ) ^ (k - 1)) * (T : ℝ)) : ℝ) ≤
        Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) * (#(extBij E₁ f₁) : ℝ) := by
    intro J
    rw [← div_le_iff₀ hext_pos]
    have hhyp := card_filter_extBij_inter_eq_hypergeometric hcardV E₁ (round2WJ f₁ J)
      (disjoint_baseAll_round2WJ f₁ J) f₁ (partXStar2 f₁) hXStar2_sub
      {j : ℕ | (j : ℝ) < (1 - 1 / (n : ℝ) ^ (k - 1)) * (T : ℝ)}
    rw [card_round2WJ hf₁ J] at hhyp
    simp only [Set.mem_ofPred_eq] at hhyp
    rw [hhyp]
    set μ : ℝ := (T : ℝ) * (#(partXStar2 f₁) : ℝ) / (N₁ : ℝ)
    have hcompl_le : N₁ - #(partXStar2 f₁) ≤ auxN k n / (2 * n ^ (k - 1)) := by
      let B := Finset.univ \ Finset.univ.map f₁
      have hBcard : #B = N₁ := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_map, Finset.card_univ, Fintype.card_coe]
      have hsub_compl : B \ partXStar2 f₁ ⊆ Finset.univ \ partXStar k n := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxNot⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxS ↦ hxNot ?_⟩
        exact Finset.mem_sdiff.mpr ⟨hxS, (Finset.mem_sdiff.mp hxB).2⟩
      have hcard_diff : #(B \ partXStar2 f₁) = N₁ - #(partXStar2 f₁) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hXStar2_sub, hBcard]
      have hcard_u : #(Finset.univ \ partXStar k n) = sizeXI k n + n * sizeXBase k n := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          card_partXStar hk]
        have hsum := sizeXI_add_sizeXStar_add_mul_le_auxN (n := n) hk
        omega
      calc N₁ - #(partXStar2 f₁) = #(B \ partXStar2 f₁) := hcard_diff.symm
        _ ≤ #(Finset.univ \ partXStar k n) := Finset.card_le_card hsub_compl
        _ = sizeXI k n + n * sizeXBase k n := hcard_u
        _ ≤ auxN k n / (2 * n ^ (k - 1)) := sizeXI_add_mul_sizeXBase_le_auxN (by omega)
    have hK₂_lb : (1 - 3 / (4 * (n : ℝ) ^ (k - 1))) * (N₁ : ℝ) ≤ (#(partXStar2 f₁) : ℝ) := by
      have h1 : 2 * n ^ (k - 1) * (N₁ - #(partXStar2 f₁)) ≤ auxN k n :=
        (Nat.mul_le_mul_left _ hcompl_le).trans (Nat.mul_div_le _ _)
      have h1R : 2 * (n : ℝ) ^ (k - 1) * ((N₁ : ℝ) - (#(partXStar2 f₁) : ℝ)) ≤
          (auxN k n : ℝ) := by
        rw [← Nat.cast_sub hK₂_le_N₁]
        exact_mod_cast h1
      have h2R : 2 * (n : ℝ) ^ (k - 1) * ((N₁ : ℝ) - (#(partXStar2 f₁) : ℝ)) ≤
          (3 / 2 : ℝ) * (N₁ : ℝ) := by linarith
      have hdiv : (N₁ : ℝ) - (#(partXStar2 f₁) : ℝ) ≤
          3 * (N₁ : ℝ) / (4 * (n : ℝ) ^ (k - 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hring : (1 - 3 / (4 * (n : ℝ) ^ (k - 1))) * (N₁ : ℝ) =
          (N₁ : ℝ) - 3 * (N₁ : ℝ) / (4 * (n : ℝ) ^ (k - 1)) := by ring
      linarith
    have hμ_lb : (1 - 3 / (4 * (n : ℝ) ^ (k - 1))) * (T : ℝ) ≤ μ := by
      dsimp [μ]
      rw [le_div_iff₀ hN₁_pos]
      have hmul := mul_le_mul_of_nonneg_left hK₂_lb hT_pos.le
      linarith
    have hμ_ub : μ ≤ (T : ℝ) := by
      dsimp [μ]
      rw [div_le_iff₀ hN₁_pos]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hK₂_le_N₁) hT_pos.le
    set L : ℝ := (1 - 1 / (n : ℝ) ^ (k - 1)) * (T : ℝ)
    set s : ℝ := μ - L
    have hs_lb : (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) ≤ s := by
      dsimp [s, L]
      have : (1 - 3 / (4 * (n : ℝ) ^ (k - 1))) * (T : ℝ) -
          (1 - 1 / (n : ℝ) ^ (k - 1)) * (T : ℝ) =
          (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) := by ring
      linarith
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lb
    have hL_nn : 0 ≤ L := by
      dsimp [L]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
        exact_mod_cast Nat.one_le_pow (k - 1) n (by omega)
      have hsub : 0 ≤ 1 - 1 / (n : ℝ) ^ (k - 1) := by
        rw [sub_nonneg, div_le_one hnkm1_pos]; exact h1
      exact mul_nonneg hsub hT_pos.le
    have hs_le_μ : s ≤ μ := by dsimp [s]; linarith
    have hset : {j : ℕ | (j : ℝ) < L} = {j : ℕ | (j : ℝ) < μ - s} := by
      ext j; simp [s]
    rw [hset]
    refine (thm_chernoff_lower hK₂_le_N₁ hT_le_N₁ hs_pos.le hs_le_μ).trans
      (Real.exp_le_exp.mpr ?_)
    change -s ^ 2 / (2 * μ) ≤ -((1 / 8192 : ℝ) * (n : ℝ) ^ 2)
    have hμ_pos : 0 < 2 * μ := by linarith
    rw [div_le_iff₀ hμ_pos]
    have hsq : ((T : ℝ) / (4 * (n : ℝ) ^ (k - 1))) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs_lb 2
    have hmul_den : ((1 / 8192 : ℝ) * (n : ℝ) ^ 2) * (2 * μ) ≤
        ((1 / 8192 : ℝ) * (n : ℝ) ^ 2) * (2 * (T : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hkey : ((1 / 8192 : ℝ) * (n : ℝ) ^ 2) * (2 * (T : ℝ)) ≤
        ((T : ℝ) / (4 * (n : ℝ) ^ (k - 1))) ^ 2 := by
      have hpos_sq : (0 : ℝ) < 16 * ((n : ℝ) ^ (k - 1)) ^ 2 := by positivity
      rw [← mul_le_mul_iff_right₀ hpos_sq]
      have hlhs : (16 * ((n : ℝ) ^ (k - 1)) ^ 2) *
          (((1 / 8192 : ℝ) * (n : ℝ) ^ 2) * (2 * (T : ℝ))) =
          (1 / 256 : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (k - 1)) ^ 2) * (T : ℝ) := by ring
      have hrhs : (16 * ((n : ℝ) ^ (k - 1)) ^ 2) * ((T : ℝ) / (4 * (n : ℝ) ^ (k - 1))) ^ 2 =
          (T : ℝ) * (T : ℝ) := by
        field_simp; ring
      rw [hlhs, hrhs]
      have hstep : (1 / 256 : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ (k - 1)) ^ 2) ≤ (T : ℝ) := by
        linarith
      exact mul_le_mul_of_nonneg_right hstep hT_pos.le
    linarith
  let Pset := (Finset.Icc 2 n).powersetCard (k - 1)
  have hTcast : (T : ℝ) = (auxT n ^ (k - 1) : ℝ) := by dsimp [T]; norm_cast
  have hunion :
      (extBij E₁ f₁).filter (fun ψ ↦ ¬ IsRound2GoodΨ f₁ ψ) ⊆
        (Finset.univ : Finset ↥Pset).biUnion fun J ↦
          ((extBij E₁ f₁).filter fun ψ ↦
              3 * (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) <
                (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXI2 f₁) : ℝ)) ∪
            ((extBij E₁ f₁).filter fun ψ ↦
              (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXStar2 f₁) : ℝ) <
                (1 - 1 / (n : ℝ) ^ (k - 1)) * (T : ℝ)) := by
    intro ψ hψ
    rcases Finset.mem_filter.mp hψ with ⟨hψE, hnot⟩
    unfold IsRound2GoodΨ at hnot
    push Not at hnot
    obtain ⟨J, hJ⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ J, ?_⟩
    by_cases h1lt : 3 * (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) <
        (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXI2 f₁) : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hψE, h1lt⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hψE, ?_⟩)
      rw [hTcast]
      exact hJ (by rw [← hTcast]; exact le_of_not_gt h1lt)
  have hcard_le :
      (#((extBij E₁ f₁).filter fun ψ ↦ ¬ IsRound2GoodΨ f₁ ψ) : ℝ) ≤
        ∑ J : ↥Pset,
          ((#((extBij E₁ f₁).filter fun ψ ↦
              3 * (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) <
                (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXI2 f₁) : ℝ)) : ℝ) +
            (#((extBij E₁ f₁).filter fun ψ ↦
              (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXStar2 f₁) : ℝ) <
                (1 - 1 / (n : ℝ) ^ (k - 1)) * (T : ℝ)) : ℝ)) := by
    have hnat : #((extBij E₁ f₁).filter fun ψ ↦ ¬ IsRound2GoodΨ f₁ ψ) ≤
        ∑ J : ↥Pset,
          (#((extBij E₁ f₁).filter fun ψ ↦
              3 * (T : ℝ) / (4 * (n : ℝ) ^ (k - 1)) <
                (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXI2 f₁) : ℝ)) +
            #((extBij E₁ f₁).filter fun ψ ↦
              (#((round2WJ f₁ J).map ψ.toEmbedding ∩ partXStar2 f₁) : ℝ) <
                (1 - 1 / (n : ℝ) ^ (k - 1)) * (T : ℝ))) :=
      (Finset.card_le_card hunion).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _))
    exact_mod_cast hnat
  have h2P : 2 * (#Pset : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
    have hPcard : #Pset = (n - 1).choose (k - 1) := by
      dsimp [Pset]; rw [Finset.card_powersetCard, Nat.card_Icc]; congr 1
    rw [hPcard]
    exact_mod_cast two_mul_choose_le_pow hk
  calc
    (#((extBij E₁ f₁).filter fun ψ ↦ ¬ IsRound2GoodΨ f₁ ψ) : ℝ)
        ≤ ∑ _J : ↥Pset, 2 * Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) *
            (#(extBij E₁ f₁) : ℝ) :=
          hcard_le.trans (Finset.sum_le_sum fun J _ ↦ by
            linarith [hper_J_up J, hper_J_low J])
    _ = (2 * (#Pset : ℝ)) * (Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) *
          (#(extBij E₁ f₁) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    _ ≤ (n : ℝ) ^ (k - 1) * (Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) *
          (#(extBij E₁ f₁) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2P (by positivity)
    _ = (n : ℝ) ^ (k - 1) * Real.exp (-((1 / 8192 : ℝ) * (n : ℝ) ^ 2)) *
          (#(extBij E₁ f₁) : ℝ) := by ring

/-! ### Round 3 consistent transversals, deterministic completion, and concentration -/

private noncomputable def round2WAll {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)) : Finset (AuxVertex k n I) :=
  (Finset.univ : Finset ↥((Finset.Icc 2 n).powersetCard (k - 1))).biUnion (round2WJ f₁)

private noncomputable def round2Exposed {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)) : Finset (AuxVertex k n I) :=
  auxVertBaseAll k n I ∪ round2WAll f₁

private noncomputable def fullTransversals {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)) :
    Finset (↥(Finset.Icc 1 n) → Fin (auxM k n)) :=
  Fintype.piFinset fun i : ↥(Finset.Icc 1 n) ↦ round2Coord f₁ i

private lemma card_fullTransversals {k n : ℕ} {I : Finset ℕ}
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁) :
    #(fullTransversals f₁) = auxT n ^ n := by
  rw [fullTransversals, Fintype.card_piFinset]
  simp_rw [card_round2Coord hf₁]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc]
  congr 1

private def resTuple {k n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (w : ↥(Finset.Icc 1 n) → Fin (auxM k n)) : ↥S → Fin (auxM k n) :=
  fun s ↦ w ⟨s.1, hS s.2⟩

private lemma card_fiber_resTuple_le {k n : ℕ} {I S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hScard : #S = k - 1)
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    {A : Finset (↥(Finset.Icc 1 n) → Fin (auxM k n))} (hA : A ⊆ fullTransversals f₁)
    (z : ↥S → Fin (auxM k n)) :
    #(A.filter fun w ↦ resTuple hS w = z) ≤ auxT n ^ (n - (k - 1)) := by
  let C := Finset.Icc 1 n \ S
  have hCsub : C ⊆ Finset.Icc 1 n := Finset.sdiff_subset
  have hCcard : #C = n - (k - 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS, Nat.card_Icc, hScard]
    omega
  let target : Finset (↥C → Fin (auxM k n)) :=
    Fintype.piFinset fun c : ↥C ↦ round2Coord f₁ ⟨c.1, hCsub c.2⟩
  have ht_card : #target = auxT n ^ (n - (k - 1)) := by
    rw [Fintype.card_piFinset]
    simp_rw [card_round2Coord hf₁]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hCcard]
  rw [← ht_card]
  refine Finset.card_le_card_of_injOn (resTuple hCsub) ?_ ?_
  · intro w hw
    have hwF := Fintype.mem_piFinset.mp (hA (Finset.mem_filter.mp hw).1)
    exact Fintype.mem_piFinset.mpr fun c ↦ hwF ⟨c.1, hCsub c.2⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hz₁ := (Finset.mem_filter.mp hw₁).2
    have hz₂ := (Finset.mem_filter.mp hw₂).2
    funext i
    by_cases hiS : i.1 ∈ S
    · have h1 := congrFun hz₁ ⟨i.1, hiS⟩
      have h2 := congrFun hz₂ ⟨i.1, hiS⟩
      exact h1.trans h2.symm
    · have hiC : i.1 ∈ C := Finset.mem_sdiff.mpr ⟨i.2, hiS⟩
      exact congrFun hEq ⟨i.1, hiC⟩

private noncomputable def consistentTransversals {k n : ℕ} {I : Finset ℕ}
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n))
    (ψ₀ : AuxVertex k n I ≃ Fin (auxN k n)) :
    Finset (↥(Finset.Icc 1 n) → Fin (auxM k n)) :=
  (fullTransversals f₁).filter fun w ↦
    ∀ J : ↥((Finset.Icc 2 n).powersetCard (k - 1)),
      ψ₀ (Sum.inl ⟨⟨J.1, mem_omegaSet_iff.mpr (Or.inr J.2)⟩,
        resTuple ((Finset.mem_powersetCard.mp J.2).1.trans
          (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2))) w⟩) ∈ partXStar2 f₁

private noncomputable def round3ZTilde {k n : ℕ} {I : Finset ℕ}
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n))
    (ψ₀ : AuxVertex k n I ≃ Fin (auxN k n)) : Finset (AuxVertex k n I) :=
  ((consistentTransversals f₁ ψ₀).image (resTuple (Finset.mem_powersetCard.mp hI).1)).map
    ⟨fun z : (↥I → Fin (auxM k n)) ↦ Sum.inl ⟨⟨I, self_mem_omegaSet k n I⟩, z⟩,
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩

private lemma disjoint_round2Exposed_round3ZTilde {k n : ℕ} {I : Finset ℕ}
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    (f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n))
    (ψ₀ : AuxVertex k n I ≃ Fin (auxN k n)) :
    Disjoint (round2Exposed f₁) (round3ZTilde hI f₁ ψ₀) := by
  rw [Finset.disjoint_right]
  intro v hvZ hvE
  rcases Finset.mem_map.mp hvZ with ⟨zI, _, rfl⟩
  rcases Finset.mem_union.mp hvE with hvB | hvW
  · rcases mem_auxVertBaseAll_iff.mp hvB with ⟨_, _, hEq⟩
    cases hEq
  · rcases Finset.mem_biUnion.mp hvW with ⟨J, _, hvJ⟩
    rcases Finset.mem_map.mp hvJ with ⟨zJ, _, hEq⟩
    have hIJ : J.1 = I := congrArg Subtype.val (Sigma.mk.inj (Sum.inl.inj hEq)).1
    exact notMem_powersetCard_Icc_two_of_one_mem h1 (hIJ ▸ J.2)

private lemma card_round3ZTilde_ge {k n : ℕ} {I : Finset ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    {ψ₀ : AuxVertex k n I ≃ Fin (auxN k n)} (hψ₀ : IsRound2GoodΨ f₁ ψ₀) :
    (1 / 2 : ℝ) * (auxT n ^ (k - 1) : ℝ) ≤ (#(round3ZTilde hI f₁ ψ₀) : ℝ) := by
  obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
  let Pset := (Finset.Icc 2 n).powersetCard (k - 1)
  have ht_pos : 0 < auxT n := auxT_pos (by omega)
  let badJ : ↥Pset → Finset (↥(Finset.Icc 1 n) → Fin (auxM k n)) := fun J ↦
    (fullTransversals f₁).filter fun w ↦
      ψ₀ (Sum.inl ⟨⟨J.1, mem_omegaSet_iff.mpr (Or.inr J.2)⟩,
        resTuple ((Finset.mem_powersetCard.mp J.2).1.trans
          (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2))) w⟩) ∉ partXStar2 f₁
  have hbad_sub : fullTransversals f₁ \ consistentTransversals f₁ ψ₀ ⊆
      (Finset.univ : Finset ↥Pset).biUnion badJ := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwF, hwNot⟩
    simp only [consistentTransversals, Finset.mem_filter, hwF, true_and] at hwNot
    push Not at hwNot
    obtain ⟨J, hJ⟩ := hwNot
    exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ J, Finset.mem_filter.mpr ⟨hwF, hJ⟩⟩
  have hbadJ_le : ∀ J : ↥Pset,
      (#(badJ J) : ℝ) ≤ ((auxT n ^ (k - 1) : ℝ) / (n : ℝ) ^ (k - 1)) *
        (auxT n ^ (n - (k - 1)) : ℝ) := by
    intro J
    have hJsub : J.1 ⊆ Finset.Icc 1 n :=
      (Finset.mem_powersetCard.mp J.2).1.trans (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2))
    have hJcard : #J.1 = k - 1 := (Finset.mem_powersetCard.mp J.2).2
    have hfib := Finset.card_le_mul_card_image (f := resTuple hJsub) (badJ J)
      (auxT n ^ (n - (k - 1))) fun z _ ↦
        card_fiber_resTuple_le hJsub hJcard hf₁ (Finset.filter_subset _ _) z
    let goodWJ := (round2WJ f₁ J).filter fun v ↦ ψ₀ v ∈ partXStar2 f₁
    have hgoodWJ_eq : #goodWJ = #((round2WJ f₁ J).map ψ₀.toEmbedding ∩ partXStar2 f₁) := by
      refine Finset.card_bij (fun v _ ↦ ψ₀ v) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvW, hvX⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨v, hvW, rfl⟩, hvX⟩
      · intro _ _ _ _ h; exact ψ₀.injective h
      · intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyW, hyX⟩
        rcases Finset.mem_map.mp hyW with ⟨v, hvW, rfl⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨hvW, hyX⟩, rfl⟩
    have himg_le : #((badJ J).image (resTuple hJsub)) ≤ #(round2WJ f₁ J \ goodWJ) := by
      refine Finset.card_le_card_of_injOn
        (fun z ↦ (Sum.inl ⟨⟨J.1, mem_omegaSet_iff.mpr (Or.inr J.2)⟩, z⟩ :
          AuxVertex k n I)) ?_ ?_
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨hwF, hwNot⟩
        have hwF' := Fintype.mem_piFinset.mp hwF
        have hmemW : (Sum.inl ⟨⟨J.1, mem_omegaSet_iff.mpr (Or.inr J.2)⟩, resTuple hJsub w⟩ :
            AuxVertex k n I) ∈ round2WJ f₁ J := by
          refine Finset.mem_map.mpr ⟨resTuple hJsub w, Fintype.mem_piFinset.mpr fun j ↦ ?_, rfl⟩
          exact hwF' (otherElemToIcc J j)
        refine Finset.mem_sdiff.mpr ⟨hmemW, fun hg ↦ hwNot (Finset.mem_filter.mp hg).2⟩
      · intro _ _ _ _ h
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
    have hdiff_card : #(round2WJ f₁ J \ goodWJ) =
        auxT n ^ (k - 1) - #((round2WJ f₁ J).map ψ₀.toEmbedding ∩ partXStar2 f₁) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _),
        card_round2WJ hf₁ J, hgoodWJ_eq]
    have hle_good : #((round2WJ f₁ J).map ψ₀.toEmbedding ∩ partXStar2 f₁) ≤ auxT n ^ (k - 1) := by
      rw [← hgoodWJ_eq, ← card_round2WJ hf₁ J]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have himg_R : (#((badJ J).image (resTuple hJsub)) : ℝ) ≤
        (auxT n ^ (k - 1) : ℝ) / (n : ℝ) ^ (k - 1) := by
      have h1 : (#(round2WJ f₁ J \ goodWJ) : ℝ) =
          (auxT n ^ (k - 1) : ℝ) -
            (#((round2WJ f₁ J).map ψ₀.toEmbedding ∩ partXStar2 f₁) : ℝ) := by
        rw [hdiff_card, Nat.cast_sub hle_good]; push_cast; rfl
      have h2 := (hψ₀ J).2
      have h3 : (#((badJ J).image (resTuple hJsub)) : ℝ) ≤ (#(round2WJ f₁ J \ goodWJ) : ℝ) :=
        by exact_mod_cast himg_le
      have hring : (auxT n ^ (k - 1) : ℝ) -
          (1 - 1 / (n : ℝ) ^ (k - 1)) * (auxT n ^ (k - 1) : ℝ) =
          (auxT n ^ (k - 1) : ℝ) / (n : ℝ) ^ (k - 1) := by ring
      linarith
    have hfibR : (#(badJ J) : ℝ) ≤
        (auxT n ^ (n - (k - 1)) : ℝ) * (#((badJ J).image (resTuple hJsub)) : ℝ) :=
      by exact_mod_cast hfib
    calc (#(badJ J) : ℝ)
        ≤ (auxT n ^ (n - (k - 1)) : ℝ) * ((auxT n ^ (k - 1) : ℝ) / (n : ℝ) ^ (k - 1)) :=
          hfibR.trans (mul_le_mul_of_nonneg_left himg_R (by positivity))
      _ = ((auxT n ^ (k - 1) : ℝ) / (n : ℝ) ^ (k - 1)) * (auxT n ^ (n - (k - 1)) : ℝ) :=
          mul_comm _ _
  have hpow_split : (auxT n ^ (k - 1) : ℝ) * (auxT n ^ (n - (k - 1)) : ℝ) =
      (auxT n ^ n : ℝ) := by
    norm_cast
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hbad_tot : (#(fullTransversals f₁ \ consistentTransversals f₁ ψ₀) : ℝ) ≤
      (1 / 2 : ℝ) * (auxT n ^ n : ℝ) := by
    have hsum_nat : #(fullTransversals f₁ \ consistentTransversals f₁ ψ₀) ≤
        ∑ J : ↥Pset, #(badJ J) :=
      (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    have hsumR : (#(fullTransversals f₁ \ consistentTransversals f₁ ψ₀) : ℝ) ≤
        ∑ J : ↥Pset, (#(badJ J) : ℝ) := by exact_mod_cast hsum_nat
    have h2P : 2 * (#Pset : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
      have hPcard : #Pset = (n - 1).choose (k - 1) := by
        dsimp [Pset]; rw [Finset.card_powersetCard, Nat.card_Icc]; congr 1
      rw [hPcard]
      exact_mod_cast two_mul_choose_le_pow hk
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnkm1_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := pow_pos hn_pos (k - 1)
    calc (#(fullTransversals f₁ \ consistentTransversals f₁ ψ₀) : ℝ)
        ≤ ∑ _J : ↥Pset, ((auxT n ^ (k - 1) : ℝ) / (n : ℝ) ^ (k - 1)) *
            (auxT n ^ (n - (k - 1)) : ℝ) :=
          hsumR.trans (Finset.sum_le_sum fun J _ ↦ hbadJ_le J)
      _ = ((#Pset : ℝ) / (n : ℝ) ^ (k - 1)) * (auxT n ^ n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ← hpow_split]
          ring
      _ ≤ (1 / 2 : ℝ) * (auxT n ^ n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hnkm1_pos]
          linarith
  have hcons_ge : (1 / 2 : ℝ) * (auxT n ^ n : ℝ) ≤ (#(consistentTransversals f₁ ψ₀) : ℝ) := by
    have hcons_sub : consistentTransversals f₁ ψ₀ ⊆ fullTransversals f₁ :=
      Finset.filter_subset _ _
    have hpart : #(fullTransversals f₁ \ consistentTransversals f₁ ψ₀) +
        #(consistentTransversals f₁ ψ₀) = auxT n ^ n := by
      rw [Finset.card_sdiff_add_card_eq_card hcons_sub, card_fullTransversals hf₁]
    have hpartR : (#(fullTransversals f₁ \ consistentTransversals f₁ ψ₀) : ℝ) +
        (#(consistentTransversals f₁ ψ₀) : ℝ) = (auxT n ^ n : ℝ) := by exact_mod_cast hpart
    linarith
  have hZ_fib := Finset.card_le_mul_card_image (f := resTuple hIsub)
    (consistentTransversals f₁ ψ₀) (auxT n ^ (n - (k - 1))) fun z _ ↦
      card_fiber_resTuple_le hIsub hIcard hf₁ (Finset.filter_subset _ _) z
  have hZTilde_card : #(round3ZTilde hI f₁ ψ₀) =
      #((consistentTransversals f₁ ψ₀).image (resTuple hIsub)) := Finset.card_map _
  rw [← hZTilde_card] at hZ_fib
  have hZ_fibR : (#(consistentTransversals f₁ ψ₀) : ℝ) ≤
      (auxT n ^ (n - (k - 1)) : ℝ) * (#(round3ZTilde hI f₁ ψ₀) : ℝ) := by exact_mod_cast hZ_fib
  have hrem_pos : (0 : ℝ) < (auxT n ^ (n - (k - 1)) : ℝ) := by
    exact_mod_cast Nat.pow_pos (n := n - (k - 1)) ht_pos
  nlinarith

private lemma isGoodBijection_of_inter_nonempty {k n : ℕ} {I : Finset ℕ}
    (hk : 3 ≤ k) (hn : k ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    {f₂ : ↥(round2Exposed f₁) ↪ Fin (auxN k n)}
    {ψ₀ ψ : AuxVertex k n I ≃ Fin (auxN k n)}
    (hψ₀E₁ : ψ₀ ∈ extBij (auxVertBaseAll k n I) f₁)
    (hψ₀E₂ : resEmb (round2Exposed f₁) ψ₀ = f₂)
    (hψE₂ : ψ ∈ extBij (round2Exposed f₁) f₂)
    (hne : #((round3ZTilde hI f₁ ψ₀).map ψ.toEmbedding ∩
      (partXI k n \ Finset.univ.map f₂)) ≠ 0) :
    IsGoodBijection (by omega) hI ψ := by
  obtain ⟨hIsub, _⟩ := Finset.mem_powersetCard.mp hI
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rcases Finset.mem_inter.mp hy with ⟨hyZ, hyXI3⟩
  rcases Finset.mem_map.mp hyZ with ⟨vI, hvIZ, rfl⟩
  rcases Finset.mem_map.mp hvIZ with ⟨zI, hzI, rfl⟩
  rcases Finset.mem_image.mp hzI with ⟨w, hwCons, rfl⟩
  rw [consistentTransversals] at hwCons
  rcases Finset.mem_filter.mp hwCons with ⟨hwFull, hwStar⟩
  have hwCoord := Fintype.mem_piFinset.mp hwFull
  have hagree : ∀ u ∈ round2Exposed f₁, ψ u = ψ₀ u := by
    intro u hu
    have hψ_res := mem_extBij_iff.mp hψE₂
    have h1 : ψ u = f₂ ⟨u, hu⟩ :=
      (resEmb_apply _ ψ ⟨u, hu⟩).symm.trans
        (congrArg (fun g : ↥(round2Exposed f₁) ↪ Fin (auxN k n) ↦ g ⟨u, hu⟩) hψ_res)
    have h2 : ψ₀ u = f₂ ⟨u, hu⟩ :=
      (resEmb_apply _ ψ₀ ⟨u, hu⟩).symm.trans
        (congrArg (fun g : ↥(round2Exposed f₁) ↪ Fin (auxN k n) ↦ g ⟨u, hu⟩) hψ₀E₂)
    exact h1.trans h2.symm
  have hψ₀_base : ∀ u : ↥(auxVertBaseAll k n I), ψ₀ u.1 = f₁ u := by
    intro u
    exact (resEmb_apply _ ψ₀ u).symm.trans
      (congrArg (fun g : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n) ↦ g u)
        (mem_extBij_iff.mp hψ₀E₁))
  let Rord := orderedAuxHypergraph (by omega : 1 ≤ k) hI ψ
  let dummy : AuxVertex k n I := Sum.inl ⟨⟨I, self_mem_omegaSet k n I⟩, resTuple hIsub w⟩
  let xNat : ℕ → AuxVertex k n I := fun i ↦
    if hi : i ∈ Finset.Icc 1 n then Sum.inr (⟨i, hi⟩, w ⟨i, hi⟩) else dummy
  let xAux : Finset ℕ → AuxVertex k n I := fun J ↦
    if hJ : J ∈ omegaSet k n I then
      Sum.inl ⟨⟨J, hJ⟩, resTuple (subset_Icc_one_of_mem_omegaSet hIsub hJ) w⟩
    else dummy
  have hxNat_in_base : ∀ (i : ℕ) (hi : i ∈ Finset.Icc 1 n),
      ψ (xNat i) ∈ partXBase k n ⟨i, hi⟩ := by
    intro i hi
    have hxEq : xNat i = (baseSubVert (k := k) (I := I) ⟨i, hi⟩ (w ⟨i, hi⟩)).1 := by
      simp only [xNat, hi, ↓reduceDIte, baseSubVert]
    have hmemE₂ : xNat i ∈ round2Exposed f₁ :=
      Finset.mem_union_left _ (hxEq ▸ (baseSubVert ⟨i, hi⟩ (w ⟨i, hi⟩)).2)
    rw [hagree _ hmemE₂, hxEq, hψ₀_base]
    exact round2Coord_mem_partXBase hf₁ (hwCoord ⟨i, hi⟩)
  have hxAuxI_in_XI : ψ (xAux I) ∈ partXI k n := by
    have hxEq : xAux I = Sum.inl ⟨⟨I, self_mem_omegaSet k n I⟩, resTuple hIsub w⟩ := by
      simp only [xAux, self_mem_omegaSet, ↓reduceDIte]
    rw [hxEq]
    exact (Finset.mem_sdiff.mp hyXI3).1
  have hxAuxJ_in_XStar : ∀ ⦃J : Finset ℕ⦄,
      (hJ : J ∈ (Finset.Icc 2 n).powersetCard (k - 1)) → ψ (xAux J) ∈ partXStar k n := by
    intro J hJ
    have hJom : J ∈ omegaSet k n I := mem_omegaSet_iff.mpr (Or.inr hJ)
    have hxEq : xAux J = Sum.inl ⟨⟨J, hJom⟩,
        resTuple ((Finset.mem_powersetCard.mp hJ).1.trans
          (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2))) w⟩ := by
      simp only [xAux, hJom, ↓reduceDIte]
    have hmemWJ : xAux J ∈ round2WJ f₁ ⟨J, hJ⟩ := by
      rw [hxEq]
      refine Finset.mem_map.mpr ⟨_, Fintype.mem_piFinset.mpr fun j ↦ ?_, rfl⟩
      exact hwCoord (otherElemToIcc ⟨J, hJ⟩ j)
    have hmemE₂ : xAux J ∈ round2Exposed f₁ :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨J, hJ⟩, Finset.mem_univ _, hmemWJ⟩)
    rw [hagree _ hmemE₂, hxEq]
    exact (Finset.mem_sdiff.mp (hwStar ⟨J, hJ⟩)).1
  let Vsub : Finset (AuxVertex k n I) :=
    (Finset.Icc 1 n).image xNat ∪ (omegaSet k n I).image xAux
  have hxAuxI_mem : xAux I ∈ Vsub :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem xAux (self_mem_omegaSet k n I))
  let xSub : ℕ → ↥Vsub := fun i ↦
    if hi : i ∈ Finset.Icc 1 n then
      ⟨xNat i, Finset.mem_union_left _ (Finset.mem_image_of_mem xNat hi)⟩
    else ⟨xAux I, hxAuxI_mem⟩
  let xAuxSub : Finset ℕ → ↥Vsub := fun J ↦
    if hJ : J ∈ omegaSet k n I then
      ⟨xAux J, Finset.mem_union_right _ (Finset.mem_image_of_mem xAux hJ)⟩
    else ⟨xAux I, hxAuxI_mem⟩
  let ordVsub : LinearOrder ↥Vsub := LinearOrder.lift' (fun u : ↥Vsub ↦ ψ u.1)
    fun u₁ u₂ h ↦ Subtype.ext (ψ.injective h)
  let emb : @OrderEmbedding ↥Vsub Rord.V ordVsub.toLE _ :=
    { toEmbedding := Function.Embedding.subtype (· ∈ Vsub)
      map_rel_iff' := Iff.rfl }
  have hedge_map : ∀ (J : Finset ℕ) (hJ : J ∈ omegaSet k n I),
      (insert (xAuxSub J) (J.image xSub)).map (Function.Embedding.subtype (· ∈ Vsub)) =
        auxEdge hIsub ⟨J, hJ⟩ (resTuple (subset_Icc_one_of_mem_omegaSet hIsub hJ) w) := by
    intro J hJ
    have hhead : (xAuxSub J).1 =
        Sum.inl ⟨⟨J, hJ⟩, resTuple (subset_Icc_one_of_mem_omegaSet hIsub hJ) w⟩ := by
      simp only [xAuxSub, xAux, hJ, ↓reduceDIte]
    ext v
    rw [Finset.mem_map, auxEdge_def, Finset.mem_insert, mem_auxBaseTransversal_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases Finset.mem_insert.mp hu with rfl | huImg
      · exact Or.inl hhead
      · rcases Finset.mem_image.mp huImg with ⟨j, hj, rfl⟩
        have hjIcc := subset_Icc_one_of_mem_omegaSet hIsub hJ hj
        right
        refine ⟨j, hj, ?_⟩
        change (xSub j).1 = _
        simp only [xSub, xNat, hjIcc, ↓reduceDIte, resTuple]
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨xAuxSub J, Finset.mem_insert_self _ _, hhead⟩
      · have hjIcc := subset_Icc_one_of_mem_omegaSet hIsub hJ hj
        refine ⟨xSub j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj), ?_⟩
        change (xSub j).1 = _
        simp only [xSub, xNat, hjIcc, ↓reduceDIte, resTuple]
  let Gsub : OrderedHypergraph.{0} k :=
    { V := ↥Vsub
      linearOrderV := ordVsub
      toUniformHypergraph :=
        { edges := (omegaSet k n I).image fun J ↦ insert (xAuxSub J) (J.image xSub)
          edge_card := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨J, hJ, rfl⟩
            rw [← Finset.card_map (Function.Embedding.subtype (· ∈ Vsub)), hedge_map J hJ]
            exact card_auxEdge (by omega) hI ⟨J, hJ⟩ _ } }
  refine isGoodBijection_iff.mpr ⟨Gsub, ?_, ordEmbeds_iff.mpr ⟨emb, isOrdEmbed_iff.mpr ?_⟩⟩
  · rw [mem_GFamily_iff]
    have h1Icc : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    refine ⟨xSub, xAuxSub, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hi1 hij hjn
      have hiIcc : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi1, by omega⟩
      have hjIcc : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hjn⟩
      change ψ (xSub i).1 < ψ (xSub j).1
      simp only [xSub, hiIcc, hjIcc, ↓reduceDIte]
      exact partXBase_lt_partXBase hij (hxNat_in_base i hiIcc) (hxNat_in_base j hjIcc)
    · intro J₁ hJ₁ J₂ hJ₂ hEq
      rw [Finset.mem_coe] at hJ₁ hJ₂
      have hvEq : (xAuxSub J₁).1 = (xAuxSub J₂).1 := congrArg Subtype.val hEq
      simp only [xAuxSub, xAux, hJ₁, hJ₂, ↓reduceDIte] at hvEq
      exact congrArg Subtype.val (Sigma.mk.inj (Sum.inl.inj hvEq)).1
    · change ψ (xAuxSub I).1 < ψ (xSub 1).1
      simp only [xAuxSub, xSub, self_mem_omegaSet, h1Icc, ↓reduceDIte]
      exact partXI_lt_partXBase hxAuxI_in_XI (hxNat_in_base 1 h1Icc)
    · intro J hJ
      have hJom : J ∈ omegaSet k n I := mem_omegaSet_iff.mpr (Or.inr hJ)
      refine ⟨?_, ?_⟩
      · change ψ (xAuxSub I).1 < ψ (xAuxSub J).1
        simp only [xAuxSub, self_mem_omegaSet, hJom, ↓reduceDIte]
        exact partXI_lt_partXStar hxAuxI_in_XI (hxAuxJ_in_XStar hJ)
      · change ψ (xAuxSub J).1 < ψ (xSub 1).1
        simp only [xAuxSub, xSub, hJom, h1Icc, ↓reduceDIte]
        exact partXStar_lt_partXBase (hxAuxJ_in_XStar hJ) (hxNat_in_base 1 h1Icc)
    · ext u
      simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image]
      rcases Finset.mem_union.mp u.2 with hu1 | hu2
      · rcases Finset.mem_image.mp hu1 with ⟨i, hi, huEq⟩
        exact Or.inl ⟨i, hi, Subtype.ext (by simp only [xSub, hi, ↓reduceDIte]; exact huEq)⟩
      · rcases Finset.mem_image.mp hu2 with ⟨J, hJ, huEq⟩
        exact Or.inr ⟨J, hJ, Subtype.ext (by simp only [xAuxSub, hJ, ↓reduceDIte]; exact huEq)⟩
    · ext e
      simp only [Gsub, OrderedHypergraph.edges_mk, Finset.mem_image]
      constructor
      · rintro ⟨J, hJ, rfl⟩
        exact ⟨J, hJ, by ext u; simp⟩
      · rintro ⟨J, hJ, rfl⟩
        exact ⟨J, hJ, by ext u; simp⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨J, hJ, rfl⟩
    change (insert (xAuxSub J) (J.image xSub)).map (Function.Embedding.subtype (· ∈ Vsub)) ∈
      (auxHypergraph (by omega) hI).edges
    rw [hedge_map J hJ]
    exact mem_auxHypergraph_edges_iff.mpr ⟨⟨J, hJ⟩, _, rfl⟩

private lemma card_partXI3_ge {k n : ℕ} {I : Finset ℕ} (hk : 3 ≤ k) (hn : 64 ≤ n)
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)}
    {f₂ : ↥(round2Exposed f₁) ↪ Fin (auxN k n)}
    {ψ₀ : AuxVertex k n I ≃ Fin (auxN k n)}
    (hψ₀E₁ : ψ₀ ∈ extBij (auxVertBaseAll k n I) f₁)
    (hψ₀E₂ : resEmb (round2Exposed f₁) ψ₀ = f₂)
    (hψ₀R2 : IsRound2GoodΨ f₁ ψ₀) :
    (1 / 16 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1) ≤
      (#(partXI k n \ Finset.univ.map f₂) : ℝ) := by
  let E₁ := auxVertBaseAll k n I
  let E₂ := round2Exposed f₁
  have hE₁_sub_E₂ : E₁ ⊆ E₂ := Finset.subset_union_left
  have hf₁_eq : ∀ u : ↥E₁, f₁ u = ψ₀ u.1 := fun u ↦
    ((resEmb_apply E₁ ψ₀ u).symm.trans
      (congrArg (fun g : ↥E₁ ↪ Fin (auxN k n) ↦ g u) (mem_extBij_iff.mp hψ₀E₁))).symm
  have hf₂_eq : ∀ u : ↥E₂, f₂ u = ψ₀ u.1 := fun u ↦
    ((resEmb_apply E₂ ψ₀ u).symm.trans
      (congrArg (fun g : ↥E₂ ↪ Fin (auxN k n) ↦ g u) hψ₀E₂)).symm
  have hmap_f₂ : Finset.univ.map f₂ =
      Finset.univ.map f₁ ∪ (round2WAll f₁).map ψ₀.toEmbedding := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_union,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨u, rfl⟩
      rw [hf₂_eq u]
      rcases Finset.mem_union.mp u.2 with hu1 | hu2
      · exact Or.inl ⟨⟨u.1, hu1⟩, hf₁_eq ⟨u.1, hu1⟩⟩
      · exact Or.inr ⟨u.1, hu2, rfl⟩
    · rintro (⟨u, rfl⟩ | ⟨v, hvW, rfl⟩)
      · exact ⟨⟨u.1, hE₁_sub_E₂ u.2⟩, (hf₂_eq ⟨u.1, hE₁_sub_E₂ u.2⟩).trans (hf₁_eq u).symm⟩
      · exact ⟨⟨v, Finset.mem_union_right _ hvW⟩, hf₂_eq ⟨v, Finset.mem_union_right _ hvW⟩⟩
  have hXI3_sdiff : partXI k n \ Finset.univ.map f₂ =
      partXI2 f₁ \ ((round2WAll f₁).map ψ₀.toEmbedding ∩ partXI2 f₁) := by
    ext y
    simp only [partXI2, hmap_f₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, not_or,
      not_and]
    tauto
  let Pset := (Finset.Icc 2 n).powersetCard (k - 1)
  have hW_inter_sub : (round2WAll f₁).map ψ₀.toEmbedding ∩ partXI2 f₁ ⊆
      (Finset.univ : Finset ↥Pset).biUnion fun J ↦
        (round2WJ f₁ J).map ψ₀.toEmbedding ∩ partXI2 f₁ := by
    intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hyW, hyX⟩
    rcases Finset.mem_map.mp hyW with ⟨v, hvW, rfl⟩
    rcases Finset.mem_biUnion.mp hvW with ⟨J, _, hvJ⟩
    exact Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ J,
      Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨v, hvJ, rfl⟩, hyX⟩⟩
  have hW_inter_le : (#((round2WAll f₁).map ψ₀.toEmbedding ∩ partXI2 f₁) : ℝ) ≤
      (3 / 8 : ℝ) * (auxT n ^ (k - 1) : ℝ) := by
    have hsum_nat : #((round2WAll f₁).map ψ₀.toEmbedding ∩ partXI2 f₁) ≤
        ∑ J : ↥Pset, #((round2WJ f₁ J).map ψ₀.toEmbedding ∩ partXI2 f₁) :=
      (Finset.card_le_card hW_inter_sub).trans Finset.card_biUnion_le
    have hsumR : (#((round2WAll f₁).map ψ₀.toEmbedding ∩ partXI2 f₁) : ℝ) ≤
        ∑ J : ↥Pset, (#((round2WJ f₁ J).map ψ₀.toEmbedding ∩ partXI2 f₁) : ℝ) :=
      by exact_mod_cast hsum_nat
    have h2P : 2 * (#Pset : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
      have hPcard : #Pset = (n - 1).choose (k - 1) := by
        dsimp [Pset]; rw [Finset.card_powersetCard, Nat.card_Icc]; congr 1
      rw [hPcard]
      exact_mod_cast two_mul_choose_le_pow hk
    have hnkm1_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
    calc (#((round2WAll f₁).map ψ₀.toEmbedding ∩ partXI2 f₁) : ℝ)
        ≤ ∑ _J : ↥Pset, 3 * (auxT n ^ (k - 1) : ℝ) / (4 * (n : ℝ) ^ (k - 1)) :=
          hsumR.trans (Finset.sum_le_sum fun J _ ↦ (hψ₀R2 J).1)
      _ = ((#Pset : ℝ) / (n : ℝ) ^ (k - 1)) * ((3 / 4 : ℝ) * (auxT n ^ (k - 1) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      _ ≤ (1 / 2 : ℝ) * ((3 / 4 : ℝ) * (auxT n ^ (k - 1) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hnkm1_pos]; linarith
      _ = (3 / 8 : ℝ) * (auxT n ^ (k - 1) : ℝ) := by ring
  have h64 := auxN_ge_64_mul_pow_mul_auxM_mul_n hk hn
  have hmn_ub : 64 * (n : ℝ) ^ (k - 1) * (auxM k n * n : ℝ) ≤ (auxN k n : ℝ) := by
    have h1 : 64 * n ^ (k - 1) * (auxM k n * n) ≤ 64 * n ^ k * (auxM k n * n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64
        (Nat.pow_le_pow_right (by omega) (by omega)))
    exact_mod_cast h1.trans h64
  have hsizeXI_lb : (auxN k n : ℝ) / (4 * (n : ℝ) ^ (k - 1)) - 1 ≤ (sizeXI k n : ℝ) := by
    set d := 4 * n ^ (k - 1)
    have hd_pos : 0 < d := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hdiv := Nat.div_add_mod (auxN k n) d
    have hlt := Nat.mod_lt (auxN k n) hd_pos
    have hnat : auxN k n < d * sizeXI k n + d := by
      rw [sizeXI_def]
      change auxN k n < d * (auxN k n / d) + d
      omega
    have hcast : (auxN k n : ℝ) < (d : ℝ) * (sizeXI k n : ℝ) + (d : ℝ) := by exact_mod_cast hnat
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hd_eq : (d : ℝ) = 4 * (n : ℝ) ^ (k - 1) := by dsimp [d]; push_cast; ring
    rw [← hd_eq, sub_le_iff_le_add, div_le_iff₀ hdR]
    linarith
  have h1_le : (1 : ℝ) ≤ (auxM k n * n : ℝ) := by
    have : 1 ≤ auxM k n * n := Nat.mul_pos (auxM_pos (by omega)) (by omega)
    exact_mod_cast this
  have hXI2_lb : (1 / 8 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1) ≤ (#(partXI2 f₁) : ℝ) := by
    have hsub_card : sizeXI k n - (auxM k n * n) ≤ #(partXI2 f₁) := by
      have h := Finset.le_card_sdiff (Finset.univ.map f₁) (partXI k n)
      rwa [card_partXI, Finset.card_map, Finset.card_univ, Fintype.card_coe,
        card_auxVertBaseAll (by omega) I] at h
    have hcast : (sizeXI k n : ℝ) - (auxM k n * n : ℝ) ≤ (#(partXI2 f₁) : ℝ) := by
      by_cases hle : auxM k n * n ≤ sizeXI k n
      · have hc : ((sizeXI k n - auxM k n * n : ℕ) : ℝ) ≤ (#(partXI2 f₁) : ℝ) :=
          by exact_mod_cast hsub_card
        rw [Nat.cast_sub hle, Nat.cast_mul] at hc
        exact hc
      · push Not at hle
        have : (sizeXI k n : ℝ) - (auxM k n * n : ℝ) ≤ 0 := by
          have hc : (sizeXI k n : ℝ) ≤ (auxM k n * n : ℝ) := by exact_mod_cast hle.le
          linarith
        exact this.trans (Nat.cast_nonneg _)
    have hmn_div : (auxM k n * n : ℝ) ≤ (auxN k n : ℝ) / (64 * (n : ℝ) ^ (k - 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hq1 : (auxN k n : ℝ) / (4 * (n : ℝ) ^ (k - 1)) =
        (1 / 4 : ℝ) * ((auxN k n : ℝ) / (n : ℝ) ^ (k - 1)) := by ring
    have hq2 : (auxN k n : ℝ) / (64 * (n : ℝ) ^ (k - 1)) =
        (1 / 64 : ℝ) * ((auxN k n : ℝ) / (n : ℝ) ^ (k - 1)) := by ring
    have hq3 : (1 / 8 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1) =
        (1 / 8 : ℝ) * ((auxN k n : ℝ) / (n : ℝ) ^ (k - 1)) := by ring
    linarith
  have hT_ub : 16 * (n : ℝ) ^ (k - 1) * (auxT n ^ (k - 1) : ℝ) ≤ (auxN k n : ℝ) := by
    have hnat : 16 * n ^ (k - 1) * auxT n ^ (k - 1) ≤ auxM k n ^ (k - 1) := by
      rw [auxM_def]
      have h1 : n * (n * n ^ 3) * n ^ (k - 2) = n ^ (k + 3) := by
        have hstep : n * (n * n ^ 3) = n ^ 5 := by ring
        rw [hstep, ← pow_add]
        congr 1; omega
      have ht_le : auxT n ≤ n ^ 3 := by rw [auxT_def]; exact Nat.div_le_self _ _
      have hbase : 4 * (n * auxT n) ≤ n ^ (k + 3) := by
        have h4 : 4 ≤ n := by omega
        have hpow1 : 1 ≤ n ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
        calc 4 * (n * auxT n) ≤ n * (n * n ^ 3) * 1 := by
              rw [mul_one]
              exact Nat.mul_le_mul h4 (Nat.mul_le_mul_left n ht_le)
          _ ≤ n * (n * n ^ 3) * n ^ (k - 2) := Nat.mul_le_mul_left _ hpow1
          _ = n ^ (k + 3) := h1
      have hpow_le := Nat.pow_le_pow_left hbase (k - 1)
      rw [mul_pow, mul_pow] at hpow_le
      have h16 : 16 ≤ 4 ^ (k - 1) := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 16 * n ^ (k - 1) * auxT n ^ (k - 1)
          ≤ 4 ^ (k - 1) * n ^ (k - 1) * auxT n ^ (k - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h16)
        _ = 4 ^ (k - 1) * (n ^ (k - 1) * auxT n ^ (k - 1)) := by ring
        _ ≤ (n ^ (k + 3)) ^ (k - 1) := hpow_le
    have h2 : auxM k n ^ (k - 1) ≤ auxN k n := by
      rw [auxN_def]
      exact (Nat.le_mul_of_pos_right _ (by omega)).trans le_add_self
    exact_mod_cast hnat.trans h2
  have hW_div : (3 / 8 : ℝ) * (auxT n ^ (k - 1) : ℝ) ≤
      (1 / 16 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1) := by
    have hnkm1_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
    rw [le_div_iff₀ hnkm1_pos]
    linarith
  have hXI3_card : (#(partXI k n \ Finset.univ.map f₂) : ℝ) = (#(partXI2 f₁) : ℝ) -
      (#((round2WAll f₁).map ψ₀.toEmbedding ∩ partXI2 f₁) : ℝ) := by
    rw [hXI3_sdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
      Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)]
  have h18_sub : (1 / 8 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1) -
      (1 / 16 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1) =
      (1 / 16 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1) := by ring
  linarith

private lemma round3_fiber_bad_card_le {k n : ℕ} {I : Finset ℕ} (hk : 3 ≤ k) (hn : 64 ≤ n)
    (hkn : k ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁)
    (f₂ : ↥(round2Exposed f₁) ↪ Fin (auxN k n))
    (hk1 : 1 ≤ k)
    [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
      IsRound2GoodΨ f₁ ψ ∧ ¬ IsGoodBijection hk1 hI ψ] :
    (#(((extBij (auxVertBaseAll k n I) f₁).filter fun ψ ↦
        IsRound2GoodΨ f₁ ψ ∧ ¬ IsGoodBijection hk1 hI ψ).filter
        fun ψ ↦ resEmb (round2Exposed f₁) ψ = f₂) : ℝ) ≤
      Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) *
        (#((extBij (auxVertBaseAll k n I) f₁).filter
          fun ψ ↦ resEmb (round2Exposed f₁) ψ = f₂) : ℝ) := by
  classical
  let E₁ := auxVertBaseAll k n I
  let E₂ := round2Exposed f₁
  have hE₁_sub_E₂ : E₁ ⊆ E₂ := Finset.subset_union_left
  have hcardV : Fintype.card (AuxVertex k n I) = auxN k n := card_auxVertex (by omega) hI h1
  let bad3 := (extBij E₁ f₁).filter fun ψ ↦
    IsRound2GoodΨ f₁ ψ ∧ ¬ IsGoodBijection hk1 hI ψ
  change (#(bad3.filter fun ψ ↦ resEmb E₂ ψ = f₂) : ℝ) ≤ _
  by_cases hne_fib : (bad3.filter fun ψ ↦ resEmb E₂ ψ = f₂).Nonempty
  · obtain ⟨ψ₀, hψ₀_mem⟩ := hne_fib
    rcases Finset.mem_filter.mp hψ₀_mem with ⟨hψ₀_bad, hψ₀_f₂⟩
    rcases Finset.mem_filter.mp hψ₀_bad with ⟨hψ₀_E₁, hψ₀_R2, _⟩
    have hext_eq : (extBij E₁ f₁).filter (fun ψ ↦ resEmb E₂ ψ = f₂) = extBij E₂ f₂ := by
      ext ψ
      simp only [mem_extBij_iff, Finset.mem_filter]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      apply Function.Embedding.ext
      intro u
      have h1u : ψ u.1 = f₂ ⟨u.1, hE₁_sub_E₂ u.2⟩ :=
        (resEmb_apply E₂ ψ ⟨u.1, hE₁_sub_E₂ u.2⟩).symm.trans
          (congrArg (fun g : ↥E₂ ↪ Fin (auxN k n) ↦ g ⟨u.1, hE₁_sub_E₂ u.2⟩) h)
      have h2u : ψ₀ u.1 = f₂ ⟨u.1, hE₁_sub_E₂ u.2⟩ :=
        (resEmb_apply E₂ ψ₀ ⟨u.1, hE₁_sub_E₂ u.2⟩).symm.trans
          (congrArg (fun g : ↥E₂ ↪ Fin (auxN k n) ↦ g ⟨u.1, hE₁_sub_E₂ u.2⟩) hψ₀_f₂)
      have h3u : ψ₀ u.1 = f₁ u :=
        (resEmb_apply E₁ ψ₀ u).symm.trans
          (congrArg (fun g : ↥E₁ ↪ Fin (auxN k n) ↦ g u) (mem_extBij_iff.mp hψ₀_E₁))
      exact (resEmb_apply E₁ ψ u).trans ((h1u.trans h2u.symm).trans h3u)
    rw [hext_eq]
    let ZT := round3ZTilde hI f₁ ψ₀
    let XI3 := partXI k n \ Finset.univ.map f₂
    have hbad_sub_zero : bad3.filter (fun ψ ↦ resEmb E₂ ψ = f₂) ⊆
        (extBij E₂ f₂).filter (fun ψ ↦ #(ZT.map ψ.toEmbedding ∩ XI3) ≤ 0) := by
      intro ψ hψ
      rcases Finset.mem_filter.mp hψ with ⟨hψb, hψf₂⟩
      rcases Finset.mem_filter.mp hψb with ⟨_, _, hnotGood⟩
      have hψE₂ : ψ ∈ extBij E₂ f₂ := mem_extBij_iff.mpr hψf₂
      refine Finset.mem_filter.mpr ⟨hψE₂, ?_⟩
      by_contra hpos
      push Not at hpos
      exact hnotGood (isGoodBijection_of_inter_nonempty hk hkn hI hf₁ hψ₀_E₁ hψ₀_f₂
        hψE₂ (Nat.ne_of_gt hpos))
    have hext2_pos : (0 : ℝ) < #(extBij E₂ f₂) :=
      Nat.cast_pos.mpr (card_extBij_pos hcardV E₂ f₂)
    have hsub_le : (#(bad3.filter fun ψ ↦ resEmb E₂ ψ = f₂) : ℝ) ≤
        (#((extBij E₂ f₂).filter fun ψ ↦ #(ZT.map ψ.toEmbedding ∩ XI3) ≤ 0) : ℝ) :=
      by exact_mod_cast Finset.card_le_card hbad_sub_zero
    refine hsub_le.trans ?_
    rw [← div_le_iff₀ hext2_pos]
    have hXI3_sub : XI3 ⊆ Finset.univ \ Finset.univ.map f₂ :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
    have hdisj := disjoint_round2Exposed_round3ZTilde hI h1 f₁ ψ₀
    have hhyp := card_filter_extBij_inter_eq_hypergeometric hcardV E₂ ZT hdisj f₂ XI3
      hXI3_sub {j : ℕ | j ≤ 0}
    simp only [Set.mem_ofPred_eq] at hhyp
    rw [hhyp]
    set N₂ : ℕ := auxN k n - #E₂
    have hN₂_le_N : N₂ ≤ auxN k n := Nat.sub_le _ _
    have hK₃_le : #XI3 ≤ N₂ := by
      refine (Finset.card_le_card hXI3_sub).trans_eq ?_
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_map, Finset.card_univ, Fintype.card_coe]
    have hZT_le : #ZT ≤ N₂ := by
      have hZT_sub : ZT ⊆ Finset.univ \ E₂ := fun v hv ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_right.mp hdisj hv⟩
      refine (Finset.card_le_card hZT_sub).trans_eq ?_
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardV]
    have hZT_ge : (1 / 2 : ℝ) * (auxT n ^ (k - 1) : ℝ) ≤ (#ZT : ℝ) :=
      card_round3ZTilde_ge hk hkn hI hf₁ hψ₀_R2
    have hXI3_ge : (1 / 16 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1) ≤ (#XI3 : ℝ) :=
      card_partXI3_ge hk hn hψ₀_E₁ hψ₀_f₂ hψ₀_R2
    set μ₃ : ℝ := (#ZT : ℝ) * (#XI3 : ℝ) / (N₂ : ℝ)
    have hμ₃_nn : 0 ≤ μ₃ := by dsimp [μ₃]; positivity
    have hset_μ : {j : ℕ | j ≤ 0} = {j : ℕ | (j : ℝ) ≤ μ₃ - μ₃} := by
      ext j; simp only [Set.mem_ofPred_eq, sub_self]; exact_mod_cast Iff.rfl
    rw [hset_μ]
    refine (thm_chernoff_lower_le hK₃_le hZT_le hμ₃_nn le_rfl).trans (Real.exp_le_exp.mpr ?_)
    have hN₂_pos : (0 : ℝ) < N₂ := by
      have ht_pos : 0 < auxT n := auxT_pos (by omega)
      have hZT_pos : (0 : ℝ) < #ZT := by
        have hpow_pos : (0 : ℝ) < (auxT n ^ (k - 1) : ℝ) := by
          exact_mod_cast Nat.pow_pos (n := k - 1) ht_pos
        linarith
      exact lt_of_lt_of_le hZT_pos (by exact_mod_cast hZT_le)
    have hN_pos : (0 : ℝ) < auxN k n := lt_of_lt_of_le hN₂_pos (by exact_mod_cast hN₂_le_N)
    have hnkm1_pos : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
    have hμ₃_lb : (1 / 8192 : ℝ) * (n : ℝ) ^ 2 ≤ μ₃ := by
      have hprod : ((1 / 2 : ℝ) * (auxT n ^ (k - 1) : ℝ)) *
          ((1 / 16 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1)) ≤ (#ZT : ℝ) * (#XI3 : ℝ) :=
        mul_le_mul hZT_ge hXI3_ge (by positivity) (by positivity)
      have hdiv1 : ((1 / 32 : ℝ) * (auxT n ^ (k - 1) : ℝ) / (n : ℝ) ^ (k - 1)) ≤
          (#ZT : ℝ) * (#XI3 : ℝ) / (auxN k n : ℝ) := by
        rw [div_le_div_iff₀ hnkm1_pos hN_pos]
        have hmul_eq : ((1 / 2 : ℝ) * (auxT n ^ (k - 1) : ℝ)) *
            ((1 / 16 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1)) * (n : ℝ) ^ (k - 1) =
            (1 / 32 : ℝ) * (auxT n ^ (k - 1) : ℝ) * (auxN k n : ℝ) := by
          field_simp; ring
        have hrhs : ((1 / 2 : ℝ) * (auxT n ^ (k - 1) : ℝ)) *
            ((1 / 16 : ℝ) * (auxN k n : ℝ) / (n : ℝ) ^ (k - 1)) * (n : ℝ) ^ (k - 1) ≤
            (#ZT : ℝ) * (#XI3 : ℝ) * (n : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hprod hnkm1_pos.le
        linarith
      have hdiv2 : (#ZT : ℝ) * (#XI3 : ℝ) / (auxN k n : ℝ) ≤ μ₃ := by
        dsimp [μ₃]
        exact div_le_div_of_nonneg_left (by positivity) hN₂_pos (by exact_mod_cast hN₂_le_N)
      have hpow_single : (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) ≤ 256 * (auxT n ^ (k - 1) : ℝ) := by
        have hnat : n ^ 2 * n ^ (k - 1) ≤ 256 * auxT n ^ (k - 1) := by
          have hle1 : n ^ (k - 1) ≤ (n ^ 2) ^ (k - 1) :=
            Nat.pow_le_pow_left (by nlinarith) _
          exact (Nat.mul_le_mul_left _ hle1).trans (pow_sq_mul_le_256_mul_auxT_pow hk (by omega))
        exact_mod_cast hnat
      have hlb : (1 / 8192 : ℝ) * (n : ℝ) ^ 2 ≤
          (1 / 32 : ℝ) * (auxT n ^ (k - 1) : ℝ) / (n : ℝ) ^ (k - 1) := by
        rw [le_div_iff₀ hnkm1_pos]
        linarith
      exact hlb.trans (hdiv1.trans hdiv2)
    have hμ₃_pos : 0 < μ₃ := lt_of_lt_of_le (by positivity) hμ₃_lb
    have hsimp : -μ₃ ^ 2 / (2 * μ₃) = -μ₃ / 2 := by field_simp
    rw [hsimp]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne_fib, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Conditional Round 3 failure bound: for every Round 1 good injection $f_1$, at most an
$\exp(-n^2 / 16384)$ fraction of bijections extending $f_1$ satisfy `IsRound2GoodΨ` while failing
`IsGoodBijection`. -/
theorem round3_bad_card_le {k n : ℕ} {I : Finset ℕ} (hk : 3 ≤ k) (hn : 64 ≤ n)
    (hkn : k ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    {f₁ : ↥(auxVertBaseAll k n I) ↪ Fin (auxN k n)} (hf₁ : IsRound1Good f₁) (hk1 : 1 ≤ k)
    [DecidablePred fun ψ : AuxVertex k n I ≃ Fin (auxN k n) ↦
      IsRound2GoodΨ f₁ ψ ∧ ¬ IsGoodBijection hk1 hI ψ] :
    (#((extBij (auxVertBaseAll k n I) f₁).filter fun ψ ↦
        IsRound2GoodΨ f₁ ψ ∧ ¬ IsGoodBijection hk1 hI ψ) : ℝ) ≤
      Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) *
        (#(extBij (auxVertBaseAll k n I) f₁) : ℝ) := by
  let E₁ := auxVertBaseAll k n I
  let E₂ := round2Exposed f₁
  let bad3 := (extBij E₁ f₁).filter fun ψ ↦
    IsRound2GoodΨ f₁ ψ ∧ ¬ IsGoodBijection hk1 hI ψ
  have hpart_bad := Finset.card_eq_sum_card_fiberwise (f := resEmb E₂) (s := bad3)
    (t := (Finset.univ : Finset (↥E₂ ↪ Fin (auxN k n)))) (fun _ _ ↦ Finset.mem_univ _)
  have hpart_ext := Finset.card_eq_sum_card_fiberwise (f := resEmb E₂) (s := extBij E₁ f₁)
    (t := (Finset.univ : Finset (↥E₂ ↪ Fin (auxN k n)))) (fun _ _ ↦ Finset.mem_univ _)
  calc
    (#bad3 : ℝ) = ∑ f₂ : ↥E₂ ↪ Fin (auxN k n),
        (#(bad3.filter fun ψ ↦ resEmb E₂ ψ = f₂) : ℝ) := by
      rw [hpart_bad, Nat.cast_sum]
    _ ≤ ∑ f₂ : ↥E₂ ↪ Fin (auxN k n),
        Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) *
          (#((extBij E₁ f₁).filter fun ψ ↦ resEmb E₂ ψ = f₂) : ℝ) :=
      Finset.sum_le_sum fun f₂ _ ↦ round3_fiber_bad_card_le hk hn hkn hI h1 hf₁ f₂ hk1
    _ = Real.exp (-((1 / 16384 : ℝ) * (n : ℝ) ^ 2)) * (#(extBij E₁ f₁) : ℝ) := by
      rw [← Finset.mul_sum, hpart_ext, Nat.cast_sum]

end Rounds2And3

end Papers.arxiv_2603_06799
