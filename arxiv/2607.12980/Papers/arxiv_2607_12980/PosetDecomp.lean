module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2607_12980.PosetConstruction
public import Papers.arxiv_2607_12980.PosetLayering
public import Papers.arxiv_2607_12980.RefinedRegularity

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_12980.HereditaryEmbedding

/-!
# Poset Regularity Decomposition and Templates

Formalizes the first half of Section 4 of *Even smaller universal posets* (`arXiv:2607.12980`):
1. Pair coloring `PairColor`, grey reduced graph $R_{\mathrm{grey}}$, and triangle-freeness
   `greyReducedGraph_cliqueFree_three`.
2. Templates $X = (t, \ell, \omega, \chi)$ (`RegularTemplate`), `templateFinset`, and template
   cardinality bound `card_templateFinset_le`.
3. Canonical block permutation $\overline{\omega}$ (`omegaBar`), consecutive intervals
   `intervalZero` / `intervalPart`, and bijection $\psi_P$ (`regularPartitionBijection`)
   satisfying `(R1)` and `(R2)`.
-/

public section

open Finset

namespace Papers.arxiv_2607_12980

/-! ### Pair Coloring and the Grey Reduced Graph $R_{\mathrm{grey}}$ -/

section PairColoring

/-- Four-color classification of pairs of parts `(V_i, V_j)` in an `ε`-regular partition. -/
inductive PairColor : Type
  | red | white | grey | black
  deriving DecidableEq, Repr

instance instFintypePairColor : Fintype PairColor where
  elems := {.red, .white, .grey, .black}
  complete x := by cases x <;> simp

@[simp] lemma card_pairColor : Fintype.card PairColor = 4 := rfl

section PairColorOf

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (ε δ : ℝ) (A B : Finset V)

/-- Color assigned to an ordered pair `(A, B)` of vertex sets in `G`. -/
@[expose] noncomputable def pairColorOf : PairColor :=
  if ¬ G.IsUniform ε A B then .red
  else if (G.edgeDensity A B : ℝ) < δ then .white
  else if (G.edgeDensity A B : ℝ) ≤ 1 - δ then .grey else .black

lemma pairColorOf_def :
    pairColorOf G ε δ A B = if ¬ G.IsUniform ε A B then .red
      else if (G.edgeDensity A B : ℝ) < δ then .white
      else if (G.edgeDensity A B : ℝ) ≤ 1 - δ then .grey else .black := rfl

@[simp] lemma pairColorOf_eq_red : pairColorOf G ε δ A B = .red ↔ ¬ G.IsUniform ε A B := by
  rw [pairColorOf_def]; split_ifs <;> simp_all

@[simp] lemma pairColorOf_eq_white :
    pairColorOf G ε δ A B = .white ↔ G.IsUniform ε A B ∧ (G.edgeDensity A B : ℝ) < δ := by
  rw [pairColorOf_def]; split_ifs <;> simp_all

@[simp] lemma pairColorOf_eq_grey :
    pairColorOf G ε δ A B = .grey ↔ G.IsUniform ε A B ∧
      δ ≤ (G.edgeDensity A B : ℝ) ∧ (G.edgeDensity A B : ℝ) ≤ 1 - δ := by
  rw [pairColorOf_def]; split_ifs <;> simp_all

@[simp] lemma pairColorOf_eq_black :
    pairColorOf G ε δ A B = .black ↔ G.IsUniform ε A B ∧
      δ ≤ (G.edgeDensity A B : ℝ) ∧ 1 - δ < (G.edgeDensity A B : ℝ) := by
  rw [pairColorOf_def]; split_ifs <;> simp_all

/-- Pair coloring is symmetric in `(A, B)`. -/
theorem pairColorOf_symm : pairColorOf G ε δ A B = pairColorOf G ε δ B A := by
  simp only [pairColorOf_def, G.isUniform_comm, G.edgeDensity_comm]

end PairColorOf

/-- Comparability graph $G_P$ on `Fin n` associated to `inst : PartialOrder (Fin n)`. -/
@[expose] def posetCompGraph {n : ℕ} (inst : PartialOrder (Fin n)) : SimpleGraph (Fin n) :=
  @comparabilityGraph (Fin n) inst

@[simp, grind =] lemma posetCompGraph_adj {n : ℕ} (inst : PartialOrder (Fin n)) (x y : Fin n) :
    (posetCompGraph inst).Adj x y ↔ x ≠ y ∧ (inst.le x y ∨ inst.le y x) := Iff.rfl

section SymChi
variable {t : ℕ} (chi : {p : Fin t × Fin t // p.1 < p.2} → PairColor)

/-- Symmetric extension of a pair coloring `chi` on `{p : Fin t × Fin t // p.1 < p.2}`. -/
@[expose] def symChi (i j : Fin t) : PairColor :=
  if hij : i < j then chi ⟨(i, j), hij⟩
  else if hji : j < i then chi ⟨(j, i), hji⟩ else .red

lemma symChi_def (i j : Fin t) :
    symChi chi i j = if hij : i < j then chi ⟨(i, j), hij⟩
      else if hji : j < i then chi ⟨(j, i), hji⟩ else .red := rfl

lemma symChi_of_lt {i j : Fin t} (hij : i < j) : symChi chi i j = chi ⟨(i, j), hij⟩ :=
  dite_eq_left hij

lemma symChi_of_gt {i j : Fin t} (hji : j < i) : symChi chi i j = chi ⟨(j, i), hji⟩ := by
  rw [symChi_def, dite_eq_right (lt_asymm hji), dite_eq_left hji]

@[simp] lemma symChi_self (i : Fin t) : symChi chi i i = .red := by simp [symChi_def]

theorem symChi_comm (i j : Fin t) : symChi chi i j = symChi chi j i := by
  rcases lt_trichotomy i j with hij | rfl | hji <;> simp [symChi_of_lt, symChi_of_gt, *]

/-- The grey reduced graph $R_{\mathrm{grey}}$ on `Fin t` determined by a pair coloring `chi`. -/
@[expose] def greyReducedGraphOfChi : SimpleGraph (Fin t) where
  Adj i j := i ≠ j ∧ symChi chi i j = .grey
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [symChi_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] lemma greyReducedGraphOfChi_adj (i j : Fin t) :
    (greyReducedGraphOfChi chi).Adj i j ↔ i ≠ j ∧ symChi chi i j = .grey := Iff.rfl

end SymChi

section PartitionChi
variable {n : ℕ} (inst : PartialOrder (Fin n))
  [DecidableRel (posetCompGraph inst).Adj] {ε : ℝ}
  (P : RegularPartition (posetCompGraph inst) ε) (δ : ℝ)

/-- Pair coloring $\chi(P)$ induced by a regular partition `P` of `posetCompGraph inst`. -/
@[expose] noncomputable def partitionChi (p : {p : Fin P.t × Fin P.t // p.1 < p.2}) : PairColor :=
  pairColorOf (posetCompGraph inst) ε δ (P.part p.1.1) (P.part p.1.2)

@[simp] lemma partitionChi_apply (i j : Fin P.t) (hij : i < j) :
    partitionChi inst P δ ⟨(i, j), hij⟩ =
      pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) := rfl

private lemma symChi_partitionChi_of_ne {i j : Fin P.t} (hij : i ≠ j) :
    symChi (partitionChi inst P δ) i j =
      pairColorOf (posetCompGraph inst) ε δ (P.part i) (P.part j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [symChi_of_lt _ hlt, partitionChi_apply]
  · exact absurd rfl hij
  · rw [symChi_of_gt _ hgt, partitionChi_apply, pairColorOf_symm]

end PartitionChi

/-- Claim 1: for every `δ > 0`, there exist `ε₀ > 0`
and `n₀ ∈ ℕ` such that for any poset `(Fin n, inst)` and any `ε`-regular partition `P` of
`posetCompGraph inst` (`0 < ε ≤ ε₀`) whose parts all have size at least `n₀`, the grey reduced
graph `greyReducedGraphOfChi (partitionChi inst P δ)` is triangle-free. -/
theorem greyReducedGraph_cliqueFree_three {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε₀ : ℝ) (n₀ : ℕ), 0 < ε₀ ∧
      ∀ {n : ℕ} (inst : PartialOrder (Fin n)) [DecidableRel (posetCompGraph inst).Adj]
        {ε : ℝ} (P : RegularPartition (posetCompGraph inst) ε),
        0 < ε → ε ≤ ε₀ → (∀ i : Fin P.t, n₀ ≤ #(P.part i)) →
          (greyReducedGraphOfChi (partitionChi inst P δ)).CliqueFree 3 := by
  obtain ⟨ε₀, n₀, hε₀_pos, hnet⟩ := exists_induced_netGraphF_of_regular.{0} hδ
  refine ⟨ε₀, n₀, hε₀_pos, ?_⟩
  intro n inst _ ε P hε₀ hε hcard S hS
  let e : Fin 3 ≃ S := (S.equivFinOfCardEq hS.2).symm
  let idx : Fin 3 → Fin P.t := fun r ↦ (e r).1
  have hidx_inj : Function.Injective idx := fun _ _ hrs ↦ e.injective (Subtype.ext hrs)
  obtain ⟨f⟩ := hnet (posetCompGraph inst) hε₀ hε (fun r ↦ P.part (idx r))
    (fun _ _ hrs ↦ P.pairwiseDisjoint (hidx_inj.ne hrs)) (fun r ↦ hcard (idx r))
    (fun r s hrs ↦ by
      have hadj := (hS.1 (e r).2 (e s).2 (hidx_inj.ne hrs)).2
      rwa [symChi_partitionChi_of_ne inst P δ (hidx_inj.ne hrs), pairColorOf_eq_grey] at hadj)
  exact (@comparabilityGraph_netGraphF_free (Fin n) inst (posetCompGraph inst)
    (posetCompGraph_adj inst)).false f

end PairColoring

/-! ### Templates and Template Cardinality Bound -/

section Templates

/-- Combinatorial template $X = (t, \ell, \omega, \chi)$ classifying an `ε`-regular partition. -/
structure RegularTemplate (n k M : ℕ) where
  /-- Number of non-exceptional parts `t` in the regular partition. -/
  t : ℕ
  /-- Lower bound `k ≤ t`. -/
  ht_ge : k ≤ t
  /-- Upper bound `t ≤ M`. -/
  ht_le : t ≤ M
  /-- Exceptional vertex set size `ℓ = |V_0|`. -/
  ell : ℕ
  /-- Trivial upper bound `ℓ ≤ n`. -/
  hell_le : ell ≤ n
  /-- Block assignment map `ω : Fin t → Fin k` with `V_i ⊆ W_{ω(i)}`. -/
  omega : Fin t → Fin k
  /-- Reduced four-coloring `χ` of unordered pairs `{i, j}` (`i < j`). -/
  chi : {p : Fin t × Fin t // p.1 < p.2} → PairColor

/-- Dependent sigma representation of `RegularTemplate n k M` used for `Fintype` and counting. -/
abbrev RegularTemplateRepr (n k M : ℕ) : Type :=
  Σ t : Finset.Icc k M,
    Fin (n + 1) × (Fin t.1 → Fin k) × ({p : Fin t.1 × Fin t.1 // p.1 < p.2} → PairColor)

/-- Equivalence between `RegularTemplate n k M` and its dependent sigma representation. -/
@[expose] def regularTemplateEquiv (n k M : ℕ) :
    RegularTemplate n k M ≃ RegularTemplateRepr n k M where
  toFun X := ⟨⟨X.t, Finset.mem_Icc.2 ⟨X.ht_ge, X.ht_le⟩⟩,
    ⟨X.ell, Nat.lt_succ_of_le X.hell_le⟩, X.omega, X.chi⟩
  invFun r := ⟨r.1.1, (Finset.mem_Icc.1 r.1.2).1, (Finset.mem_Icc.1 r.1.2).2,
    r.2.1.1, Nat.le_of_lt_succ r.2.1.2, r.2.2.1, r.2.2.2⟩
  left_inv X := by cases X; rfl
  right_inv r := by rcases r with ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩; rfl

instance instDecidableEqRegularTemplate (n k M : ℕ) : DecidableEq (RegularTemplate n k M) :=
  Equiv.decidableEq (regularTemplateEquiv n k M)

instance instFintypeRegularTemplate (n k M : ℕ) : Fintype (RegularTemplate n k M) :=
  Fintype.ofEquiv _ (regularTemplateEquiv n k M).symm

/-- The finite set $\mathcal{X}$ of templates with exceptional set size `ℓ ≤ ε n`. -/
@[expose] noncomputable def templateFinset (n k M : ℕ) (ε : ℝ) :
    Finset (RegularTemplate n k M) :=
  Finset.univ.filter fun X ↦ (X.ell : ℝ) ≤ ε * (n : ℝ)

@[simp, grind =] lemma mem_templateFinset {n k M : ℕ} {ε : ℝ} {X : RegularTemplate n k M} :
    X ∈ templateFinset n k M ε ↔ (X.ell : ℝ) ≤ ε * (n : ℝ) := by simp [templateFinset]

private lemma card_strictPairs_fin (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} ≃
        {p : Fin m × Fin m // p.1 < p.2} ⊕ Fin m :=
      { toFun := fun ⟨(i, j), hij⟩ ↦
          if hj : j = Fin.last m then Sum.inr ⟨i.1, by rw [hj] at hij; exact hij⟩
          else let j' : Fin m := j.castPred hj
            have hij' : i.1 < j'.1 := by simpa [j', Fin.coe_castPred] using Fin.lt_def.1 hij
            Sum.inl ⟨(⟨i.1, lt_trans hij' j'.2⟩, j'), hij'⟩
        invFun := fun
          | Sum.inl ⟨(i, j), hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
          | Sum.inr i => ⟨(i.castSucc, Fin.last m), i.2⟩
        left_inv := fun ⟨(i, j), hij⟩ ↦ by by_cases hj : j = Fin.last m <;> simp_all
        right_inv := fun
          | Sum.inl ⟨(i, j), hij⟩ => by simp [Fin.castSucc_ne_last j]
          | Sum.inr i => by simp }
    calc Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2}
        = Fintype.card ({p : Fin m × Fin m // p.1 < p.2} ⊕ Fin m) := Fintype.card_congr e
      _ = m.choose 2 + m := by rw [Fintype.card_sum, ih, Fintype.card_fin]
      _ = (m + 1).choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private abbrev TemplateBoundedRepr (n k M : ℕ) (ε : ℝ) : Type :=
  Σ t : Finset.Icc k M, {ell : Fin (n + 1) // (ell.1 : ℝ) ≤ ε * (n : ℝ)} ×
    (Fin t.1 → Fin k) × ({p : Fin t.1 × Fin t.1 // p.1 < p.2} → PairColor)

/-- Template count bound:
$|\mathcal{X}| \le (\lfloor \varepsilon n \rfloor + 1) \sum_{t = k}^M k^t 4^{\binom{t}{2}}$. -/
theorem card_templateFinset_le (n k M : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    #(templateFinset n k M ε) ≤
      (⌊ε * (n : ℝ)⌋₊ + 1) * ∑ t ∈ Finset.Icc k M, k ^ t * 4 ^ (t.choose 2) := by
  classical
  let toRepr : {X : RegularTemplate n k M // X ∈ templateFinset n k M ε} →
      TemplateBoundedRepr n k M ε := fun ⟨X, hX⟩ ↦
    ⟨⟨X.t, Finset.mem_Icc.2 ⟨X.ht_ge, X.ht_le⟩⟩,
      ⟨⟨X.ell, Nat.lt_succ_of_le X.hell_le⟩, mem_templateFinset.1 hX⟩, X.omega, X.chi⟩
  have h_inj : Function.Injective toRepr := fun ⟨X, _⟩ ⟨Y, _⟩ hXY ↦ Subtype.ext
    ((regularTemplateEquiv n k M).injective (by
      have ht : X.t = Y.t := congrArg (fun z ↦ z.1.1) hXY
      cases X; cases Y; dsimp at ht; subst ht; cases hXY; rfl))
  have h_ell_le :
      Fintype.card {ell : Fin (n + 1) // (ell.1 : ℝ) ≤ ε * (n : ℝ)} ≤ ⌊ε * (n : ℝ)⌋₊ + 1 := by
    let toFin : {ell : Fin (n + 1) // (ell.1 : ℝ) ≤ ε * (n : ℝ)} → Fin (⌊ε * (n : ℝ)⌋₊ + 1) :=
      fun ell ↦ ⟨ell.1.1,
        Nat.lt_succ_of_le ((Nat.le_floor_iff (mul_nonneg hε (Nat.cast_nonneg n))).2 ell.2)⟩
    simpa using Fintype.card_le_of_injective toFin fun _ _ hab ↦
      Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (⌊ε * (n : ℝ)⌋₊ + 1) → ℕ) hab))
  calc #(templateFinset n k M ε)
      = Fintype.card {X : RegularTemplate n k M // X ∈ templateFinset n k M ε} :=
        (Fintype.card_coe _).symm
    _ ≤ Fintype.card (TemplateBoundedRepr n k M ε) := Fintype.card_le_of_injective toRepr h_inj
    _ = ∑ t : Finset.Icc k M, Fintype.card {ell : Fin (n + 1) // (ell.1 : ℝ) ≤ ε * (n : ℝ)} *
          (k ^ t.1 * 4 ^ (t.1.choose 2)) := by
        simp [Fintype.card_sigma, Fintype.card_prod, card_strictPairs_fin]
    _ ≤ ∑ t : Finset.Icc k M, (⌊ε * (n : ℝ)⌋₊ + 1) * (k ^ t.1 * 4 ^ (t.1.choose 2)) :=
        Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul_right _ h_ell_le
    _ = (⌊ε * (n : ℝ)⌋₊ + 1) * ∑ t ∈ Finset.Icc k M, k ^ t * 4 ^ (t.choose 2) := by
        rw [← Finset.mul_sum,
          Finset.sum_coe_sort (Finset.Icc k M) (fun t ↦ k ^ t * 4 ^ (t.choose 2))]

/-- Real-valued template count bound. -/
theorem card_templateFinset_le_real (n k M : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (#(templateFinset n k M ε) : ℝ) ≤
      (ε * (n : ℝ) + 1) * ∑ t ∈ Finset.Icc k M, (k : ℝ) ^ t * (4 : ℝ) ^ (t.choose 2) := by
  have hnat : (#(templateFinset n k M ε) : ℝ) ≤ ((⌊ε * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) *
      Nat.cast (∑ t ∈ Finset.Icc k M, k ^ t * 4 ^ (t.choose 2)) := by
    exact_mod_cast card_templateFinset_le n k M hε
  have hfl : (⌊ε * (n : ℝ)⌋₊ : ℝ) ≤ ε * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg n))
  push_cast at hnat; exact hnat.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

section TemplateOfPartition

variable {n k M : ℕ} (inst : PartialOrder (Fin n))
  [DecidableRel (posetCompGraph inst).Adj] {ε : ℝ}
  (P : RegularPartition (posetCompGraph inst) ε)
  (ht_ge : k ≤ P.t) (ht_le : P.t ≤ M) (ω : Fin P.t → Fin k) (δ : ℝ)

/-- Template $X(P) = (t, |V_0|, \omega, \chi(P))$ associated to an `ε`-regular partition `P`. -/
@[expose] noncomputable def templateOfPartition : RegularTemplate n k M where
  t := P.t; ht_ge := ht_ge; ht_le := ht_le
  ell := #P.V0; hell_le := by simpa using P.V0.card_le_univ
  omega := ω; chi := partitionChi inst P δ

@[simp] lemma templateOfPartition_t : (templateOfPartition inst P ht_ge ht_le ω δ).t = P.t := rfl

@[simp] lemma templateOfPartition_ell :
    (templateOfPartition inst P ht_ge ht_le ω δ).ell = #P.V0 := rfl

@[simp] lemma templateOfPartition_omega :
    (templateOfPartition inst P ht_ge ht_le ω δ).omega = ω := rfl

@[simp] lemma templateOfPartition_chi :
    (templateOfPartition inst P ht_ge ht_le ω δ).chi = partitionChi inst P δ := rfl

/-- Every regular partition `P` maps into `templateFinset n k M ε`. -/
theorem templateOfPartition_mem_templateFinset :
    templateOfPartition inst P ht_ge ht_le ω δ ∈ templateFinset n k M ε := by
  rw [mem_templateFinset]; simpa using P.card_V0_le

end TemplateOfPartition
end Templates

/-! ### Canonical Block Permutation $\overline{\omega}$, Intervals, and Bijection $\psi_P$ -/

section PartitionBijection

private def omegaKey {t k : ℕ} (ω : Fin t → Fin k) (i : Fin t) : Fin k ×ₗ Fin t := toLex (ω i, i)

private lemma omegaKey_injective {t k : ℕ} (ω : Fin t → Fin k) :
    Function.Injective (omegaKey ω) := fun _ _ hab ↦ (Prod.ext_iff.1 (toLex.injective hab)).2

private noncomputable def omegaOrdIso {t k : ℕ} (ω : Fin t → Fin k) :
    Fin t ≃o Finset.univ.image (omegaKey ω) :=
  (Finset.univ.image (omegaKey ω)).orderIsoOfFin (by
    rw [Finset.card_image_of_injective _ (omegaKey_injective ω),
      Finset.card_univ, Fintype.card_fin])

/-- Canonical permutation $\overline{\omega} : \mathrm{Fin}\,t \simeq \mathrm{Fin}\,t$ sorting
part indices lexicographically by `(ω i, i)`. -/
noncomputable def omegaBar {t k : ℕ} (ω : Fin t → Fin k) : Fin t ≃ Fin t :=
  (Equiv.ofBijective (fun i ↦ ⟨omegaKey ω i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ hab ↦ omegaKey_injective ω (congrArg Subtype.val hab),
     fun ⟨_, hy⟩ ↦ by rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩).trans
    (omegaOrdIso ω).symm.toEquiv

/-- Characterization of `<` under `omegaBar ω`: lexicographic comparison of `(ω i, i)`. -/
theorem omegaBar_lt_iff {t k : ℕ} (ω : Fin t → Fin k) {i j : Fin t} :
    omegaBar ω i < omegaBar ω j ↔ ω i < ω j ∨ (ω i = ω j ∧ i < j) := by
  have h (x : Fin t) : (omegaOrdIso ω (omegaBar ω x)).1 = omegaKey ω x := by
    simp only [omegaBar, Equiv.trans_apply, RelIso.coe_fn_toEquiv, OrderIso.apply_symm_apply]; rfl
  rw [← (omegaOrdIso ω).lt_iff_lt, ← Subtype.coe_lt_coe, h i, h j]; exact Prod.Lex.toLex_lt_toLex

theorem omegaBar_lt_of_lt {t k : ℕ} (ω : Fin t → Fin k) {i j : Fin t} (hij : ω i < ω j) :
    omegaBar ω i < omegaBar ω j := (omegaBar_lt_iff ω).2 (Or.inl hij)
theorem omegaBar_lt_of_eq_of_lt {t k : ℕ} (ω : Fin t → Fin k) {i j : Fin t}
    (heq : ω i = ω j) (hij : i < j) :
    omegaBar ω i < omegaBar ω j := (omegaBar_lt_iff ω).2 (Or.inr ⟨heq, hij⟩)

/-- Initial interval $I_0 = \{0, \dots, \ell - 1\}$ in `Fin n`. -/
@[expose] def intervalZero (n ell : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.1 < ell
@[simp, grind =] lemma mem_intervalZero {n ell : ℕ} {x : Fin n} :
    x ∈ intervalZero n ell ↔ x.1 < ell := by simp [intervalZero]

/-- Consecutive interval $I_{r + 1}$ of length $m = (n - \ell) / t$ in `Fin n`. -/
@[expose] def intervalPart (n ell t : ℕ) (r : Fin t) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦
    ell + r.1 * ((n - ell) / t) ≤ x.1 ∧ x.1 < ell + (r.1 + 1) * ((n - ell) / t)
@[simp, grind =] lemma mem_intervalPart {n ell t : ℕ} {r : Fin t} {x : Fin n} :
    x ∈ intervalPart n ell t r ↔
      ell + r.1 * ((n - ell) / t) ≤ x.1 ∧ x.1 < ell + (r.1 + 1) * ((n - ell) / t) := by
  simp [intervalPart]

/-- Interval $I_{\overline{\omega}(i)}$ in `Fin n` determined by a template `X` for part `i`. -/
@[expose] noncomputable def templateInterval {n k M : ℕ} (X : RegularTemplate n k M)
    (i : Fin X.t) : Finset (Fin n) :=
  intervalPart n X.ell X.t (omegaBar X.omega i)
lemma templateInterval_def {n k M : ℕ} (X : RegularTemplate n k M) (i : Fin X.t) :
    templateInterval X i = intervalPart n X.ell X.t (omegaBar X.omega i) := rfl

theorem card_intervalZero {n ell : ℕ} (hell : ell ≤ n) : #(intervalZero n ell) = ell :=
  (Finset.card_bij (fun a ha ↦ (⟨a, lt_of_lt_of_le (Finset.mem_range.1 ha) hell⟩ : Fin n))
    (fun _ ha ↦ mem_intervalZero.2 (Finset.mem_range.1 ha))
    (fun _ _ _ _ hab ↦ congrArg Fin.val hab)
    (fun x hx ↦ ⟨x.1, Finset.mem_range.2 (mem_intervalZero.1 hx), Fin.ext rfl⟩)).symm.trans
    (Finset.card_range ell)
theorem card_intervalPart {n ell t : ℕ} (hell : ell ≤ n) (r : Fin t) :
    #(intervalPart n ell t r) = (n - ell) / t := by
  have h1 : (r.1 + 1) * ((n - ell) / t) ≤ t * ((n - ell) / t) := Nat.mul_le_mul_right _ r.2
  have h2 : t * ((n - ell) / t) ≤ n - ell := Nat.mul_div_le (n - ell) t
  have hsucc : (r.1 + 1) * ((n - ell) / t) = r.1 * ((n - ell) / t) + (n - ell) / t :=
    Nat.succ_mul r.1 _
  refine (Finset.card_bij
    (fun a ha ↦ (⟨ell + r.1 * ((n - ell) / t) + a,
      by have := Finset.mem_range.1 ha; omega⟩ : Fin n))
    (fun a ha ↦ mem_intervalPart.2
      ⟨Nat.le_add_right _ _, by have := Finset.mem_range.1 ha; dsimp; omega⟩)
    (fun _ _ _ _ hab ↦ by have hval := congrArg Fin.val hab; dsimp at hval; omega)
    (fun x hx ↦ ?_)).symm.trans (Finset.card_range _)
  obtain ⟨hlo, hhi⟩ := mem_intervalPart.1 hx
  exact ⟨x.1 - (ell + r.1 * ((n - ell) / t)),
    Finset.mem_range.2 (by omega), Fin.ext (by dsimp; omega)⟩
theorem disjoint_intervalZero_intervalPart (n ell t : ℕ) (r : Fin t) :
    Disjoint (intervalZero n ell) (intervalPart n ell t r) := by
  rw [Finset.disjoint_left]; intro x hx0 hxr
  have := mem_intervalZero.1 hx0; have := (mem_intervalPart.1 hxr).1; omega
theorem intervalPart_pairwiseDisjoint (n ell t : ℕ) :
    Pairwise fun r s : Fin t ↦ Disjoint (intervalPart n ell t r) (intervalPart n ell t s) := by
  intro r s hrs; rw [Finset.disjoint_left]; intro x hxr hxs
  obtain ⟨hr1, hr2⟩ := mem_intervalPart.1 hxr; obtain ⟨hs1, hs2⟩ := mem_intervalPart.1 hxs
  rcases lt_trichotomy r.1 s.1 with hlt | heq | hgt
  · have : (r.1 + 1) * ((n - ell) / t) ≤ s.1 * ((n - ell) / t) := Nat.mul_le_mul_right _ hlt
    omega
  · exact hrs (Fin.ext heq)
  · have : (s.1 + 1) * ((n - ell) / t) ≤ r.1 * ((n - ell) / t) := Nat.mul_le_mul_right _ hgt
    omega
theorem intervalPart_lt_of_lt {n ell t : ℕ} {r s : Fin t} (hrs : r < s)
    {x y : Fin n} (hx : x ∈ intervalPart n ell t r) (hy : y ∈ intervalPart n ell t s) :
    x < y := by
  have := (mem_intervalPart.1 hx).2; have := (mem_intervalPart.1 hy).1
  have : (r.1 + 1) * ((n - ell) / t) ≤ s.1 * ((n - ell) / t) := Nat.mul_le_mul_right _ hrs
  exact Fin.lt_def.2 (by omega)
/-- Equal part size `#(P.part i) = (|V| - |V₀|) / t` in any `RegularPartition`. -/
theorem card_part_eq_div {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    (P : RegularPartition G ε) (i : Fin P.t) :
    #(P.part i) = (Fintype.card V - #P.V0) / P.t := by
  have hdisj : Disjoint P.V0 (Finset.univ.biUnion P.part) := by
    rw [Finset.disjoint_biUnion_right]; exact fun j _ ↦ P.disj_V0 j
  have hsum : Fintype.card V = #P.V0 + P.t * #(P.part i) := by
    calc Fintype.card V = #(P.V0 ∪ Finset.univ.biUnion P.part) := by
          rw [P.cover, Finset.card_univ]
      _ = #P.V0 + ∑ j : Fin P.t, #(P.part j) := by
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_biUnion fun a _ b _ hab ↦ P.pairwiseDisjoint hab]
      _ = #P.V0 + P.t * #(P.part i) := by
          rw [Finset.sum_congr rfl fun j _ ↦ P.equitable j i]; simp
  have hsub : Fintype.card V - #P.V0 = P.t * #(P.part i) := by omega
  rw [hsub, Nat.mul_div_cancel_left _ P.ht_pos]

section BijectionDefs

variable {n k : ℕ} (inst : PartialOrder (Fin n))
  [DecidableRel (posetCompGraph inst).Adj] {ε : ℝ}
  (P : RegularPartition (posetCompGraph inst) ε)

private lemma exists_mem_part {x : Fin n} (hx0 : x ∉ P.V0) : ∃ i : Fin P.t, x ∈ P.part i := by
  rcases Finset.mem_union.1 (P.cover ▸ Finset.mem_univ x) with h0 | hbi
  · exact absurd h0 hx0
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hbi; exact ⟨i, hi⟩

private noncomputable def equivV0 : P.V0 ≃ intervalZero n #P.V0 :=
  Finset.equivOfCardEq (card_intervalZero (by simpa using P.V0.card_le_univ)).symm

private noncomputable def equivPart (ω : Fin P.t → Fin k) (i : Fin P.t) :
    P.part i ≃ intervalPart n #P.V0 P.t (omegaBar ω i) :=
  Finset.equivOfCardEq (by
    rw [card_part_eq_div P i, Fintype.card_fin,
      card_intervalPart (by simpa using P.V0.card_le_univ)])

private noncomputable def regularPartitionFun (ω : Fin P.t → Fin k) (x : Fin n) : Fin n := by
  classical
  exact if hx0 : x ∈ P.V0 then (equivV0 inst P ⟨x, hx0⟩).1
  else let h := exists_mem_part inst P hx0
    (equivPart inst P ω (Classical.choose h) ⟨x, Classical.choose_spec h⟩).1

private lemma regularPartitionFun_apply_V0 (ω : Fin P.t → Fin k) {x : Fin n} (hx : x ∈ P.V0) :
    regularPartitionFun inst P ω x = (equivV0 inst P ⟨x, hx⟩).1 := by
  classical simp only [regularPartitionFun, dite_eq_left hx]

private lemma regularPartitionFun_apply_part (ω : Fin P.t → Fin k) {x : Fin n}
    {i : Fin P.t} (hi : x ∈ P.part i) :
    regularPartitionFun inst P ω x = (equivPart inst P ω i ⟨x, hi⟩).1 := by
  classical
  simp only [regularPartitionFun, dite_eq_right (Finset.disjoint_right.1 (P.disj_V0 i) hi)]
  generalize_proofs h1; set j := Classical.choose h1
  have hji : j = i := by
    by_contra hne
    exact Finset.disjoint_left.1 (P.pairwiseDisjoint hne) (Classical.choose_spec h1) hi
  subst hji; rfl

private lemma regularPartitionFun_injective (ω : Fin P.t → Fin k) :
    Function.Injective (regularPartitionFun inst P ω) := by
  intro x y hxy
  by_cases hx0 : x ∈ P.V0 <;> by_cases hy0 : y ∈ P.V0
  · simp only [regularPartitionFun_apply_V0 inst P ω hx0,
      regularPartitionFun_apply_V0 inst P ω hy0] at hxy
    exact congrArg Subtype.val ((equivV0 inst P).injective (Subtype.ext hxy))
  · obtain ⟨j, hj⟩ := exists_mem_part inst P hy0
    simp only [regularPartitionFun_apply_V0 inst P ω hx0,
      regularPartitionFun_apply_part inst P ω hj] at hxy
    exact absurd (equivPart inst P ω j ⟨y, hj⟩).2 (Finset.disjoint_left.1
      (disjoint_intervalZero_intervalPart n #P.V0 P.t _) (hxy ▸ (equivV0 inst P ⟨x, hx0⟩).2))
  · obtain ⟨i, hi⟩ := exists_mem_part inst P hx0
    simp only [regularPartitionFun_apply_part inst P ω hi,
      regularPartitionFun_apply_V0 inst P ω hy0] at hxy
    exact absurd (equivPart inst P ω i ⟨x, hi⟩).2 (Finset.disjoint_left.1
      (disjoint_intervalZero_intervalPart n #P.V0 P.t _) (hxy.symm ▸ (equivV0 inst P ⟨y, hy0⟩).2))
  · obtain ⟨i, hi⟩ := exists_mem_part inst P hx0; obtain ⟨j, hj⟩ := exists_mem_part inst P hy0
    simp only [regularPartitionFun_apply_part inst P ω hi,
      regularPartitionFun_apply_part inst P ω hj] at hxy
    have hij : i = j := (omegaBar ω).injective (by
      by_contra hne; exact Finset.disjoint_left.1 (intervalPart_pairwiseDisjoint n #P.V0 P.t hne)
        (hxy ▸ (equivPart inst P ω i ⟨x, hi⟩).2) (equivPart inst P ω j ⟨y, hj⟩).2)
    subst hij; exact congrArg Subtype.val ((equivPart inst P ω i).injective (Subtype.ext hxy))

/-- Bijection $\psi_P : \mathrm{Fin}\,n \simeq \mathrm{Fin}\,n$ mapping $V_0$ onto $I_0$ and each
part $V_i$ onto $I_{\overline{\omega}(i)}$. -/
noncomputable def regularPartitionBijection (ω : Fin P.t → Fin k) : Fin n ≃ Fin n :=
  Equiv.ofBijective (regularPartitionFun inst P ω)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨regularPartitionFun_injective inst P ω, rfl⟩)

/-- `regularPartitionBijection` maps $V_0$ onto $I_0$. -/
theorem regularPartitionBijection_image_V0 (ω : Fin P.t → Fin k) :
    Finset.image (regularPartitionBijection inst P ω) P.V0 = intervalZero n #P.V0 := by
  refine Finset.eq_of_subset_of_card_le (fun _ hy ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    change regularPartitionFun inst P ω x ∈ _; rw [regularPartitionFun_apply_V0 inst P ω hx]
    exact (equivV0 inst P ⟨x, hx⟩).2
  · rw [Finset.card_image_of_injective _ (regularPartitionBijection inst P ω).injective,
      card_intervalZero (by simpa using P.V0.card_le_univ)]

/-- `regularPartitionBijection` maps each part $V_i$ onto $I_{\overline{\omega}(i)}$. -/
theorem regularPartitionBijection_image_part (ω : Fin P.t → Fin k) (i : Fin P.t) :
    Finset.image (regularPartitionBijection inst P ω) (P.part i) =
      intervalPart n #P.V0 P.t (omegaBar ω i) := by
  refine Finset.eq_of_subset_of_card_le (fun _ hy ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    change regularPartitionFun inst P ω x ∈ _; rw [regularPartitionFun_apply_part inst P ω hx]
    exact (equivPart inst P ω i ⟨x, hx⟩).2
  · rw [Finset.card_image_of_injective _ (regularPartitionBijection inst P ω).injective,
      card_part_eq_div P i, Fintype.card_fin,
      card_intervalPart (by simpa using P.V0.card_le_univ)]

theorem regularPartitionBijection_image_part_eq_templateInterval {M : ℕ}
    (ht_ge : k ≤ P.t) (ht_le : P.t ≤ M) (ω : Fin P.t → Fin k) (δ : ℝ) (i : Fin P.t) :
    Finset.image (regularPartitionBijection inst P ω) (P.part i) =
      templateInterval (templateOfPartition inst P ht_ge ht_le ω δ) i :=
  regularPartitionBijection_image_part inst P ω i

/-- Property `(R1)`: if $\overline{\omega}(i) < \overline{\omega}(j)$, then
every element of $\psi_P(V_i)$ precedes every element of $\psi_P(V_j)$ in `Fin n`. -/
theorem regularPartitionBijection_order (ω : Fin P.t → Fin k)
    {i j : Fin P.t} (hij : omegaBar ω i < omegaBar ω j) {x y : Fin n}
    (hx : x ∈ Finset.image (regularPartitionBijection inst P ω) (P.part i))
    (hy : y ∈ Finset.image (regularPartitionBijection inst P ω) (P.part j)) : x < y := by
  rw [regularPartitionBijection_image_part] at hx hy; exact intervalPart_lt_of_lt hij hx hy

end BijectionDefs

/-- Property `(R2)`: if $X(P_1) = X(P_2)$, then
$\psi_{P_1}(V_{1,0}) = \psi_{P_2}(V_{2,0})$ and $\psi_{P_1}(V_{1,i}) = \psi_{P_2}(V_{2,i})$. -/
theorem regularPartitionBijection_template_uniqueness {n k M : ℕ}
    (inst₁ inst₂ : PartialOrder (Fin n))
    [DecidableRel (posetCompGraph inst₁).Adj] [DecidableRel (posetCompGraph inst₂).Adj]
    {ε₁ ε₂ : ℝ}
    (P₁ : RegularPartition (posetCompGraph inst₁) ε₁)
    (P₂ : RegularPartition (posetCompGraph inst₂) ε₂)
    (ht1_ge : k ≤ P₁.t) (ht1_le : P₁.t ≤ M) (ω₁ : Fin P₁.t → Fin k) (δ₁ : ℝ)
    (ht2_ge : k ≤ P₂.t) (ht2_le : P₂.t ≤ M) (ω₂ : Fin P₂.t → Fin k) (δ₂ : ℝ)
    (hX : templateOfPartition inst₁ P₁ ht1_ge ht1_le ω₁ δ₁ =
      templateOfPartition inst₂ P₂ ht2_ge ht2_le ω₂ δ₂) :
    Finset.image (regularPartitionBijection inst₁ P₁ ω₁) P₁.V0 =
      Finset.image (regularPartitionBijection inst₂ P₂ ω₂) P₂.V0 ∧
    ∀ (i : Fin P₁.t) (ht : P₁.t = P₂.t),
      Finset.image (regularPartitionBijection inst₁ P₁ ω₁) (P₁.part i) =
        Finset.image (regularPartitionBijection inst₂ P₂ ω₂) (P₂.part (i.cast ht)) := by
  have hell : #P₁.V0 = #P₂.V0 := congrArg RegularTemplate.ell hX
  have hcongr : ∀ (X₁ X₂ : RegularTemplate n k M) (h : X₁ = X₂) (i : Fin X₁.t),
      templateInterval X₁ i = templateInterval X₂ (i.cast (congrArg RegularTemplate.t h)) := by
    rintro _ _ rfl _; rfl
  exact ⟨by rw [regularPartitionBijection_image_V0, regularPartitionBijection_image_V0, hell],
    fun i ht ↦ by
      rw [regularPartitionBijection_image_part_eq_templateInterval inst₁ P₁ ht1_ge ht1_le ω₁ δ₁ i,
        regularPartitionBijection_image_part_eq_templateInterval inst₂ P₂ ht2_ge ht2_le ω₂ δ₂
          (i.cast ht)]
      exact hcongr _ _ hX i⟩
end PartitionBijection
end Papers.arxiv_2607_12980
