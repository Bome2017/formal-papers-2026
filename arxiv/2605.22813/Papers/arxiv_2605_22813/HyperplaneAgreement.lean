module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.Grassmannian
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hyperplane Agreement Lemma (Section 3)

This module formalizes Section 3 (*The Hyperplane Agreement Lemma*, `main.tex:496-832`) of
`arXiv:2605.22813`:

## Main results

* `chebyshev_hyperplaneCount`: **Claim 3.3** (`clm: chebyshev sampling`) — Chebyshev concentration
  of the number $N(x)$ of hyperplanes containing a random point $x \in \mathbb{F}_q^n$.
* `hyperplane_sampling_lemma`: **Lemma 3.2** (`lm: sampling points v2`) — two-sided comparison
  $\frac{1}{2}(\mu(S) - \frac{4q}{M}) \le \nu_{\mathcal{W}}(S) \le 2\mu(S) + \frac{8q}{M}$.
* `raz_safra_transitive_subgraph`: **Lemma 3.4** (`lm: transitive subgraph`, Raz–Safra 1997
  Lemma 2) — proved unconditionally from scratch: every finite graph $G$ becomes transitive after
  removing at most $3\sqrt{\beta(G)} |V|^2$ edges.
* `exists_large_clique_of_transitive`: every transitive graph on $|V|$ vertices contains a clique
  of size at least $2 |E(H)| / |V|$.

The consistency graph analysis (**Lemmas 3.5 and 3.6**) and the main **Hyperplane Agreement Lemma**
(**Lemma 3.1**) are proved in `HyperplaneAgreementMain.lean`.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset Submodule

section SamplingLemma

variable {F : Type*} [Field F] [Fintype F]

/-- Uniform measure $\mu(S) = |S| / q^n$ on subsets $S \subseteq \mathbb{F}_q^n$
(`main.tex:533`). -/
noncomputable def uniformMeasure {n : ℕ} (S : Finset (Fin n → F)) : ℝ :=
  (S.card : ℝ) / ((Fintype.card F : ℝ) ^ n)

omit [Field F] in
theorem uniformMeasure_eq {n : ℕ} (S : Finset (Fin n → F)) :
    uniformMeasure S = (S.card : ℝ) / ((Fintype.card F : ℝ) ^ n) := by
  unfold uniformMeasure; rfl

/-- Incidence count $N_{\mathcal{W}}(x) = |\{W \in \mathcal{W} \mid x \in W\}|$
(`eq: number of containing hyperplanes`, `main.tex:541`). -/
noncomputable def hyperplaneCount {n : ℕ} (W : Finset (LinearSubspaceK F n (n - 1)))
    (x : Fin n → F) : ℕ :=
  let _ : DecidablePred (fun H : LinearSubspaceK F n (n - 1) ↦ x ∈ H.1) := Classical.decPred _
  (W.filter fun H ↦ x ∈ H.1).card

/-- Hyperplane sampling measure $\nu_{\mathcal{W}}(S) = \sum_{x \in S} \frac{N(x)}{M q^{n-1}}$
(`eq: sampling measure formula`, `main.tex:545`). -/
noncomputable def samplingMeasure {n : ℕ} (W : Finset (LinearSubspaceK F n (n - 1)))
    (S : Finset (Fin n → F)) : ℝ :=
  (∑ x ∈ S, (hyperplaneCount W x : ℝ)) / ((W.card : ℝ) * (Fintype.card F : ℝ) ^ (n - 1))

theorem samplingMeasure_eq_avg {n : ℕ} (W : Finset (LinearSubspaceK F n (n - 1)))
    (S : Finset (Fin n → F)) :
    let _ : ∀ H : LinearSubspaceK F n (n - 1), DecidablePred (fun x : Fin n → F ↦ x ∈ H.1) :=
      fun _ ↦ Classical.decPred _
    samplingMeasure W S =
      (∑ H ∈ W, ((S.filter fun x ↦ x ∈ H.1).card : ℝ)) /
        ((W.card : ℝ) * (Fintype.card F : ℝ) ^ (n - 1)) := by
  classical
  intro _
  unfold samplingMeasure hyperplaneCount
  congr 1
  have h1 : ∀ x : Fin n → F,
      ((@Finset.filter _ (fun H : LinearSubspaceK F n (n - 1) ↦ x ∈ H.1)
          (Classical.decPred _) W).card : ℝ) =
        ∑ H ∈ W, if x ∈ H.1 then (1 : ℝ) else 0 := fun x ↦ by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]

/-- Cardinality of a subspace `V` of `Fin n → F` as a `Finset` equals `q ^ finrank F V`. -/
private theorem card_filter_mem_submodule {n : ℕ} (V : Submodule F (Fin n → F))
    [DecidablePred (fun x : Fin n → F ↦ x ∈ V)] :
    (Finset.univ.filter fun x : Fin n → F ↦ x ∈ V).card =
      Fintype.card F ^ Module.finrank F V := by
  classical
  have h1 : (Finset.univ.filter fun x : Fin n → F ↦ x ∈ V).card = Fintype.card V := by
    rw [Fintype.card_subtype]
  rw [h1, Module.card_eq_pow_finrank (K := F) (V := V)]

omit [Fintype F] in
/-- Intersection of two distinct linear hyperplanes has codimension `2` (`n ≥ 2`). -/
private theorem finrank_inf_hyperplanes {n : ℕ} (H₁ H₂ : LinearSubspaceK F n (n - 1))
    (hne : H₁ ≠ H₂) : Module.finrank F (H₁.1 ⊓ H₂.1 : Submodule F (Fin n → F)) = n - 2 := by
  have hsup : H₁.1 ⊔ H₂.1 = ⊤ := by
    by_contra hne_top
    have hlt : Module.finrank F (H₁.1 ⊔ H₂.1 : Submodule F (Fin n → F)) < n := by
      have hle := Submodule.finrank_lt hne_top
      rwa [Module.finrank_pi, Fintype.card_fin] at hle
    have hge : n - 1 ≤ Module.finrank F (H₁.1 ⊔ H₂.1 : Submodule F (Fin n → F)) := by
      calc n - 1 = Module.finrank F H₁.1 := H₁.2.symm
        _ ≤ Module.finrank F (H₁.1 ⊔ H₂.1 : Submodule F (Fin n → F)) :=
            Submodule.finrank_mono le_sup_left
    have heq1 : H₁.1 = H₁.1 ⊔ H₂.1 :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [H₁.2]; omega)
    have heq2 : H₂.1 = H₁.1 ⊔ H₂.1 :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [H₂.2]; omega)
    exact hne (Subtype.ext (heq1.trans heq2.symm))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq H₁.1 H₂.1
  rw [hsup, finrank_top, Module.finrank_pi, Fintype.card_fin, H₁.2, H₂.2] at hadd
  omega

/-- **Claim 3.3** (`clm: chebyshev sampling`, `main.tex:561-600`):
For `n ≥ 1`, any nonempty collection `W` of `M = W.card` distinct hyperplanes in `F^n`, and any
`c > 0`,
`Pr_x [ |N(x) - M/q| ≥ c M / q ] ≤ q / (c^2 M)`. -/
theorem chebyshev_hyperplaneCount {n : ℕ} (hn : 1 ≤ n)
    (W : Finset (LinearSubspaceK F n (n - 1))) (hW : W.Nonempty) {c : ℝ} (hc : 0 < c) :
    let _ : DecidablePred (fun x : Fin n → F ↦
        c * (W.card : ℝ) / (Fintype.card F : ℝ) ≤
          |(hyperplaneCount W x : ℝ) - (W.card : ℝ) / (Fintype.card F : ℝ)|) :=
      Classical.decPred _
    ((Finset.univ.filter fun x : Fin n → F ↦
        c * (W.card : ℝ) / (Fintype.card F : ℝ) ≤
          |(hyperplaneCount W x : ℝ) - (W.card : ℝ) / (Fintype.card F : ℝ)|).card : ℝ) /
      ((Fintype.card F : ℝ) ^ n) ≤ (Fintype.card F : ℝ) / (c ^ 2 * (W.card : ℝ)) := by
  classical
  intro _
  set M : ℝ := (W.card : ℝ)
  set q : ℝ := (Fintype.card F : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr hW.card_pos
  have hqpos : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  have hqn_pos : 0 < q ^ n := pow_pos hqpos n
  have hqpow : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  -- First moment: `∑ x, N(x) = M * q^(n - 1)`
  have hsum1 : ∑ x : Fin n → F, (hyperplaneCount W x : ℝ) = M * q ^ (n - 1) := by
    have hind : ∀ x : Fin n → F,
        (hyperplaneCount W x : ℝ) = ∑ H ∈ W, if x ∈ H.1 then (1 : ℝ) else 0 := fun x ↦ by
      unfold hyperplaneCount
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    simp_rw [hind]
    rw [Finset.sum_comm]
    have hH : ∀ H ∈ W, (∑ x : Fin n → F, if x ∈ H.1 then (1 : ℝ) else 0) = q ^ (n - 1) := by
      intro H _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_mem_submodule H.1, H.2, Nat.cast_pow]
    rw [Finset.sum_congr rfl hH, Finset.sum_const, nsmul_eq_mul]
  -- Second moment: `∑ x, N(x)^2 ≤ M * q^(n - 1) + M * (M - 1) * q^(n - 2)` (exact when `n ≥ 2`)
  have hsum2 : ∑ x : Fin n → F, (hyperplaneCount W x : ℝ) ^ 2 ≤
      M * q ^ (n - 1) + M ^ 2 * q ^ n / q ^ 2 := by
    have hind : ∀ x : Fin n → F,
        (hyperplaneCount W x : ℝ) ^ 2 =
          ∑ H₁ ∈ W, ∑ H₂ ∈ W, if x ∈ H₁.1 ∧ x ∈ H₂.1 then (1 : ℝ) else 0 := fun x ↦ by
      have h1 : (hyperplaneCount W x : ℝ) = ∑ H ∈ W, if x ∈ H.1 then (1 : ℝ) else 0 := by
        unfold hyperplaneCount
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H₂ _ ↦ by split_ifs <;> simp_all
    simp_rw [hind]
    rw [Finset.sum_comm]
    have hswap :
        ∑ H₁ ∈ W, ∑ x : Fin n → F, ∑ H₂ ∈ W, (if x ∈ H₁.1 ∧ x ∈ H₂.1 then (1 : ℝ) else 0) =
        ∑ H₁ ∈ W, ∑ H₂ ∈ W, ((Finset.univ.filter fun x : Fin n → F ↦
            x ∈ (H₁.1 ⊓ H₂.1 : Submodule F (Fin n → F))).card : ℝ) := by
      refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H₂ _ ↦ ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp_all [Submodule.mem_inf]
    rw [hswap]
    have hterm : ∀ H₁ ∈ W, ∀ H₂ ∈ W,
        ((Finset.univ.filter fun x : Fin n → F ↦
            x ∈ (H₁.1 ⊓ H₂.1 : Submodule F (Fin n → F))).card : ℝ) ≤
          (if H₁ = H₂ then q ^ (n - 1) else q ^ n / q ^ 2) := by
      intro H₁ _ H₂ _
      rw [card_filter_mem_submodule, Nat.cast_pow]
      split_ifs with heq
      · subst heq; rw [inf_idem, H₁.2]
      · have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n = 1 := by omega
          subst hn1
          have hbot1 : H₁.1 = ⊥ := Submodule.finrank_eq_zero.mp H₁.2
          have hbot2 : H₂.1 = ⊥ := Submodule.finrank_eq_zero.mp H₂.2
          exact heq (Subtype.ext (hbot1.trans hbot2.symm))
        rw [finrank_inf_hyperplanes H₁ H₂ heq]
        have hpow2 : q ^ (n - 2) * q ^ 2 = q ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hn2]
        have heq_div : q ^ (n - 2) = q ^ n / q ^ 2 :=
          (eq_div_iff (pow_ne_zero 2 (ne_of_gt hqpos))).mpr hpow2
        exact le_of_eq heq_div
    calc
      ∑ H₁ ∈ W, ∑ H₂ ∈ W, ((Finset.univ.filter fun x : Fin n → F ↦
            x ∈ (H₁.1 ⊓ H₂.1 : Submodule F (Fin n → F))).card : ℝ)
        ≤ ∑ H₁ ∈ W, ∑ H₂ ∈ W, (if H₁ = H₂ then q ^ (n - 1) else q ^ n / q ^ 2) :=
          Finset.sum_le_sum fun H₁ h₁ ↦ Finset.sum_le_sum fun H₂ h₂ ↦ hterm H₁ h₁ H₂ h₂
      _ ≤ ∑ H₁ ∈ W, (q ^ (n - 1) + M * (q ^ n / q ^ 2)) := by
          refine Finset.sum_le_sum fun H₁ h₁ ↦ ?_
          have hle_sum :
              ∑ H₂ ∈ W, (if H₁ = H₂ then q ^ (n - 1) else q ^ n / q ^ 2) ≤
                ∑ H₂ ∈ W, ((if H₁ = H₂ then q ^ (n - 1) else 0) + q ^ n / q ^ 2) :=
            Finset.sum_le_sum fun H₂ _ ↦ by
              split_ifs <;> linarith [show (0 : ℝ) ≤ q ^ n / q ^ 2 by positivity]
          refine hle_sum.trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq W H₁, Finset.sum_const, nsmul_eq_mul]
          simp only [h₁, ↓reduceIte]
          exact le_rfl
      _ = M * q ^ (n - 1) + M ^ 2 * q ^ n / q ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Variance sum: `∑ x, (N(x) - M / q)^2 ≤ M * q^(n - 1)`
  have hvar : ∑ x : Fin n → F, ((hyperplaneCount W x : ℝ) - M / q) ^ 2 ≤ M * q ^ (n - 1) := by
    have hexpand : ∑ x : Fin n → F, ((hyperplaneCount W x : ℝ) - M / q) ^ 2 =
        (∑ x : Fin n → F, (hyperplaneCount W x : ℝ) ^ 2) -
          2 * (M / q) * (∑ x : Fin n → F, (hyperplaneCount W x : ℝ)) +
          q ^ n * (M / q) ^ 2 := by
      have hterm : ∀ x : Fin n → F,
          ((hyperplaneCount W x : ℝ) - M / q) ^ 2 =
            (hyperplaneCount W x : ℝ) ^ 2 - 2 * (M / q) * (hyperplaneCount W x : ℝ) +
              (M / q) ^ 2 := fun x ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow]
      rfl
    rw [hexpand, hsum1]
    have hcancel : 2 * (M / q) * (M * q ^ (n - 1)) = 2 * (M ^ 2 * q ^ n / q ^ 2) := by
      rw [hqpow]; field_simp
    have hcancel2 : q ^ n * (M / q) ^ 2 = M ^ 2 * q ^ n / q ^ 2 := by field_simp
    linarith
  -- Chebyshev / Markov inequality
  let bad : Finset (Fin n → F) :=
    Finset.univ.filter fun x : Fin n → F ↦ c * M / q ≤ |(hyperplaneCount W x : ℝ) - M / q|
  have hmarkov : (bad.card : ℝ) * (c * M / q) ^ 2 ≤
      ∑ x : Fin n → F, ((hyperplaneCount W x : ℝ) - M / q) ^ 2 := by
    calc
      (bad.card : ℝ) * (c * M / q) ^ 2
        = ∑ _x ∈ bad, (c * M / q) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, ((hyperplaneCount W x : ℝ) - M / q) ^ 2 := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hge := (Finset.mem_filter.mp hx).2
          rw [← sq_abs ((hyperplaneCount W x : ℝ) - M / q)]
          exact pow_le_pow_left₀ (by positivity) hge 2
      _ ≤ ∑ x : Fin n → F, ((hyperplaneCount W x : ℝ) - M / q) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _
  have hbad_le : (bad.card : ℝ) * (c * M / q) ^ 2 ≤ M * q ^ (n - 1) := hmarkov.trans hvar
  have hgoal : (bad.card : ℝ) / q ^ n ≤ q / (c ^ 2 * M) := by
    rw [div_le_div_iff₀ hqn_pos (by positivity)]
    have hmul : (bad.card : ℝ) * (c ^ 2 * M) * (M / q ^ 2) = (bad.card : ℝ) * (c * M / q) ^ 2 := by
      ring
    have hrhs : q * q ^ n * (M / q ^ 2) = M * q ^ (n - 1) := by
      rw [hqpow]; field_simp
    have hpos_fac : 0 < M / q ^ 2 := by positivity
    nlinarith
  convert hgoal using 2
  congr 2
  ext x
  simp [bad, M, q]

/-- **Lemma 3.2 (Sampling Lemma)** (`lm: sampling points v2`, `main.tex:551-648`):
For `n ≥ 1`, any nonempty collection `W` of `M = W.card` distinct hyperplanes in `F^n`, and any
subset `S : Finset (Fin n → F)`,
`(1 / 2) * (μ(S) - 4 q / M) ≤ ν_W(S) ≤ 2 μ(S) + 8 q / M`. -/
theorem hyperplane_sampling_lemma {n : ℕ} (hn : 1 ≤ n)
    (W : Finset (LinearSubspaceK F n (n - 1))) (hW : W.Nonempty) (S : Finset (Fin n → F)) :
    (1 / 2 : ℝ) * (uniformMeasure S - 4 * (Fintype.card F : ℝ) / (W.card : ℝ)) ≤
        samplingMeasure W S ∧
      samplingMeasure W S ≤
        2 * uniformMeasure S + 8 * (Fintype.card F : ℝ) / (W.card : ℝ) := by
  classical
  set M : ℝ := (W.card : ℝ)
  set q : ℝ := (Fintype.card F : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr hW.card_pos
  have hqpos : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  have hqn_pos : 0 < q ^ n := pow_pos hqpos n
  have hqn1_pos : 0 < q ^ (n - 1) := pow_pos hqpos (n - 1)
  have hqpow : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  constructor
  · -- Lower bound
    let Sgood : Finset (Fin n → F) :=
      S.filter fun x ↦ M / (2 * q) ≤ (hyperplaneCount W x : ℝ)
    let badAll : Finset (Fin n → F) :=
      Finset.univ.filter fun x ↦ (hyperplaneCount W x : ℝ) < M / (2 * q)
    have hbad_sub : S \ Sgood ⊆ badAll := by
      intro x hx
      simp only [Finset.mem_sdiff, Sgood, Finset.mem_filter, not_and, not_le] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2 hx.1⟩
    have hcheb := chebyshev_hyperplaneCount hn W hW (c := (1 : ℝ) / 2) (by norm_num)
    have hbad_le_cheb : badAll.card ≤
        (Finset.univ.filter fun x : Fin n → F ↦
          (1 : ℝ) / 2 * M / q ≤ |(hyperplaneCount W x : ℝ) - M / q|).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have h1 : M / (2 * q) ≤ M / q - (hyperplaneCount W x : ℝ) := by
        have : M / q - M / (2 * q) = M / (2 * q) := by ring
        linarith
      have h2 : (1 : ℝ) / 2 * M / q = M / (2 * q) := by ring
      rw [h2]
      exact h1.trans (neg_le_abs _ |>.trans' (by linarith))
    have hbad_prob : (badAll.card : ℝ) / q ^ n ≤ 4 * q / M := by
      have h1 : (badAll.card : ℝ) / q ^ n ≤ q / (((1 : ℝ) / 2) ^ 2 * M) := by
        have hle : (badAll.card : ℝ) ≤ ((Finset.univ.filter fun x : Fin n → F ↦
            (1 : ℝ) / 2 * M / q ≤ |(hyperplaneCount W x : ℝ) - M / q|).card : ℝ) := by
          exact_mod_cast hbad_le_cheb
        have hcheb' : ((Finset.univ.filter fun x : Fin n → F ↦
            (1 : ℝ) / 2 * M / q ≤ |(hyperplaneCount W x : ℝ) - M / q|).card : ℝ) / q ^ n ≤
            q / (((1 : ℝ) / 2) ^ 2 * M) := by convert hcheb
        exact (div_le_div_of_nonneg_right hle hqn_pos.le).trans hcheb'
      have h2 : q / (((1 : ℝ) / 2) ^ 2 * M) = 4 * q / M := by field_simp; ring
      linarith
    have hSgood_card : (S.card : ℝ) - (badAll.card : ℝ) ≤ (Sgood.card : ℝ) := by
      have hsub : Sgood ⊆ S := Finset.filter_subset _ S
      have hsum : (S \ Sgood).card + Sgood.card = S.card := Finset.card_sdiff_add_card_eq_card hsub
      have hle : (S \ Sgood).card ≤ badAll.card := Finset.card_le_card hbad_sub
      have : S.card ≤ Sgood.card + badAll.card := by omega
      have hcast : (S.card : ℝ) ≤ (Sgood.card : ℝ) + (badAll.card : ℝ) := by exact_mod_cast this
      linarith
    have hsum_ge : (Sgood.card : ℝ) * (M / (2 * q)) ≤ ∑ x ∈ S, (hyperplaneCount W x : ℝ) := by
      calc
        (Sgood.card : ℝ) * (M / (2 * q))
          = ∑ _x ∈ Sgood, (M / (2 * q)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Sgood, (hyperplaneCount W x : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x ∈ S, (hyperplaneCount W x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
              (fun _ _ _ ↦ by positivity)
    unfold samplingMeasure uniformMeasure
    have h1 : (Sgood.card : ℝ) / (2 * q ^ n) ≤
        (∑ x ∈ S, (hyperplaneCount W x : ℝ)) / (M * q ^ (n - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcalc : (Sgood.card : ℝ) * (M * q ^ (n - 1)) =
          (Sgood.card : ℝ) * (M / (2 * q)) * (2 * q ^ n) := by
        rw [hqpow]; field_simp
      rw [hcalc]
      exact mul_le_mul_of_nonneg_right hsum_ge (by positivity)
    have h2 : (1 / 2 : ℝ) * ((S.card : ℝ) / q ^ n - 4 * q / M) ≤
        (Sgood.card : ℝ) / (2 * q ^ n) := by
      have hdiv : ((S.card : ℝ) - (badAll.card : ℝ)) / q ^ n ≤ (Sgood.card : ℝ) / q ^ n :=
        div_le_div_of_nonneg_right hSgood_card hqn_pos.le
      rw [sub_div] at hdiv
      have : (Sgood.card : ℝ) / (2 * q ^ n) = (1 / 2 : ℝ) * ((Sgood.card : ℝ) / q ^ n) := by ring
      rw [this]
      linarith
    exact h2.trans h1
  · -- Upper bound via finite dyadic shells `i = 1, ..., Fintype.card F`
    let K := Fintype.card F
    let S0 : Finset (Fin n → F) := S.filter fun x ↦ (hyperplaneCount W x : ℝ) < 2 * M / q
    let shell (i : ℕ) : Finset (Fin n → F) :=
      Finset.univ.filter fun x ↦
        (2 : ℝ) ^ i * M / q ≤ (hyperplaneCount W x : ℝ) ∧
          (hyperplaneCount W x : ℝ) < (2 : ℝ) ^ (i + 1) * M / q
    have hcover : ∀ x ∈ S, x ∈ S0 ∨ ∃ i ∈ Finset.Icc 1 K, x ∈ shell i := by
      intro x hx
      by_cases hlt : (hyperplaneCount W x : ℝ) < 2 * M / q
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hlt⟩)
      · right
        push Not at hlt
        have hNleM : (hyperplaneCount W x : ℝ) ≤ M := by
          unfold hyperplaneCount
          exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ W))
        have hqlt : q < (2 : ℝ) ^ (K + 1) := by
          have h1 : K < 2 ^ (K + 1) := (Nat.lt_two_pow_self (n := K)).trans
            (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self K))
          have h2 : (K : ℝ) < ((2 ^ (K + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr h1
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
        have hupper : (hyperplaneCount W x : ℝ) < (2 : ℝ) ^ (K + 1) * M / q := by
          rw [lt_div_iff₀ hqpos]
          nlinarith
        -- Pick the largest `i ∈ [1, K]` with `2^i * M / q ≤ N(x)`
        let valid : Finset ℕ := (Finset.Icc 1 K).filter fun i ↦
          (2 : ℝ) ^ i * M / q ≤ (hyperplaneCount W x : ℝ)
        have h1mem : 1 ∈ valid := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, by simpa using hlt⟩
          exact (card_field_ge_two F).trans' (by omega)
        obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image valid id ⟨1, h1mem⟩
        have hi₀_icc := (Finset.mem_filter.mp hi₀_mem).1
        have hi₀_ge := (Finset.mem_filter.mp hi₀_mem).2
        refine ⟨i₀, hi₀_icc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_ge, ?_⟩⟩
        by_contra hge_next
        push Not at hge_next
        have hi₀_leK : i₀ ≤ K := (Finset.mem_Icc.mp hi₀_icc).2
        by_cases heqK : i₀ = K
        · subst heqK; linarith
        · have hnext_mem : i₀ + 1 ∈ valid := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge_next⟩
          have := hi₀_max (i₀ + 1) hnext_mem
          simp only [id_eq] at this
          omega
    -- Bound the sum over `S` by `S0` + shells `1..K`
    have hsum_le : ∑ x ∈ S, (hyperplaneCount W x : ℝ) ≤
        (S.card : ℝ) * (2 * M / q) +
          ∑ i ∈ Finset.Icc 1 K, ((shell i).card : ℝ) * ((2 : ℝ) ^ (i + 1) * M / q) := by
      have hsub : S ⊆ S0 ∪ (Finset.Icc 1 K).biUnion shell := by
        intro x hx
        rcases hcover x hx with h0 | ⟨i, hi, hsi⟩
        · exact Finset.mem_union_left _ h0
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hsi⟩)
      have hsum_union : ∀ A B : Finset (Fin n → F),
          ∑ x ∈ A ∪ B, (hyperplaneCount W x : ℝ) ≤
            (∑ x ∈ A, (hyperplaneCount W x : ℝ)) + ∑ x ∈ B, (hyperplaneCount W x : ℝ) := by
        intro A B
        have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
          (f := fun x ↦ (hyperplaneCount W x : ℝ))
        have hnonneg : 0 ≤ ∑ x ∈ A ∩ B, (hyperplaneCount W x : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        linarith
      have hsum_biUnion : ∀ T : Finset ℕ,
          ∑ x ∈ T.biUnion shell, (hyperplaneCount W x : ℝ) ≤
            ∑ i ∈ T, ∑ x ∈ shell i, (hyperplaneCount W x : ℝ) := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          exact (hsum_union (shell a) (T.biUnion shell)).trans (add_le_add le_rfl ih)
      calc
        ∑ x ∈ S, (hyperplaneCount W x : ℝ)
          ≤ ∑ x ∈ S0 ∪ (Finset.Icc 1 K).biUnion shell, (hyperplaneCount W x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
        _ ≤ (∑ x ∈ S0, (hyperplaneCount W x : ℝ)) +
              ∑ x ∈ (Finset.Icc 1 K).biUnion shell, (hyperplaneCount W x : ℝ) :=
            hsum_union S0 _
        _ ≤ (S.card : ℝ) * (2 * M / q) +
              ∑ i ∈ Finset.Icc 1 K, ∑ x ∈ shell i, (hyperplaneCount W x : ℝ) := by
            gcongr
            · calc
                ∑ x ∈ S0, (hyperplaneCount W x : ℝ)
                  ≤ ∑ _x ∈ S0, (2 * M / q) :=
                    Finset.sum_le_sum fun x hx ↦ le_of_lt (Finset.mem_filter.mp hx).2
                _ = (S0.card : ℝ) * (2 * M / q) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (S.card : ℝ) * (2 * M / q) :=
                    mul_le_mul_of_nonneg_right
                      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ S)))
                      (by positivity)
            · exact hsum_biUnion (Finset.Icc 1 K)
        _ ≤ (S.card : ℝ) * (2 * M / q) +
              ∑ i ∈ Finset.Icc 1 K, ((shell i).card : ℝ) * ((2 : ℝ) ^ (i + 1) * M / q) := by
            gcongr with i _
            calc
              ∑ x ∈ shell i, (hyperplaneCount W x : ℝ)
                ≤ ∑ _x ∈ shell i, ((2 : ℝ) ^ (i + 1) * M / q) :=
                  Finset.sum_le_sum fun x hx ↦ le_of_lt (Finset.mem_filter.mp hx).2.2
              _ = ((shell i).card : ℝ) * ((2 : ℝ) ^ (i + 1) * M / q) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
    -- Bound each shell via Claim 3.3 with `c = 2^i - 1`
    have hshell_bound : ∀ i ∈ Finset.Icc 1 K,
        ((shell i).card : ℝ) * ((2 : ℝ) ^ (i + 1) * M / q) / (M * q ^ (n - 1)) ≤
          (q / M) * ((8 : ℝ) / (2 : ℝ) ^ i) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have h2i_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ i := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi1
      have hcpos : (0 : ℝ) < (2 : ℝ) ^ i - 1 := by linarith
      have hcheb := chebyshev_hyperplaneCount hn W hW (c := (2 : ℝ) ^ i - 1) hcpos
      have hsub : (shell i).card ≤
          (Finset.univ.filter fun x : Fin n → F ↦
            ((2 : ℝ) ^ i - 1) * M / q ≤ |(hyperplaneCount W x : ℝ) - M / q|).card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        have hge := (Finset.mem_filter.mp hx).2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : ((2 : ℝ) ^ i - 1) * M / q ≤ (hyperplaneCount W x : ℝ) - M / q := by
          have : ((2 : ℝ) ^ i - 1) * M / q = (2 : ℝ) ^ i * M / q - M / q := by ring
          linarith
        exact h1.trans (le_abs_self _)
      have hprob : ((shell i).card : ℝ) / q ^ n ≤ q / (((2 : ℝ) ^ i - 1) ^ 2 * M) := by
        have hle : ((shell i).card : ℝ) ≤ ((Finset.univ.filter fun x : Fin n → F ↦
            ((2 : ℝ) ^ i - 1) * M / q ≤ |(hyperplaneCount W x : ℝ) - M / q|).card : ℝ) := by
          exact_mod_cast hsub
        have hcheb' : ((Finset.univ.filter fun x : Fin n → F ↦
            ((2 : ℝ) ^ i - 1) * M / q ≤ |(hyperplaneCount W x : ℝ) - M / q|).card : ℝ) / q ^ n ≤
            q / (((2 : ℝ) ^ i - 1) ^ 2 * M) := by convert hcheb
        exact (div_le_div_of_nonneg_right hle hqn_pos.le).trans hcheb'
      have hrat : (2 : ℝ) ^ (i + 1) / ((2 : ℝ) ^ i - 1) ^ 2 ≤ 8 / (2 : ℝ) ^ i := by
        rw [div_le_div_iff₀ (pow_pos hcpos 2) (by positivity)]
        rw [pow_succ]
        nlinarith
      have hrewrite :
          ((shell i).card : ℝ) * ((2 : ℝ) ^ (i + 1) * M / q) / (M * q ^ (n - 1)) =
          (((shell i).card : ℝ) / q ^ n) * (2 : ℝ) ^ (i + 1) := by
        rw [hqpow]; field_simp
      rw [hrewrite]
      calc
        (((shell i).card : ℝ) / q ^ n) * (2 : ℝ) ^ (i + 1)
          ≤ (q / (((2 : ℝ) ^ i - 1) ^ 2 * M)) * (2 : ℝ) ^ (i + 1) :=
            mul_le_mul_of_nonneg_right hprob (by positivity)
        _ = (q / M) * ((2 : ℝ) ^ (i + 1) / ((2 : ℝ) ^ i - 1) ^ 2) := by field_simp
        _ ≤ (q / M) * (8 / (2 : ℝ) ^ i) := mul_le_mul_of_nonneg_left hrat (by positivity)
    -- Telescoping bound `∑_{i=1}^K 8 / 2^i ≤ 8`
    have hgeom : ∑ i ∈ Finset.Icc 1 K, ((8 : ℝ) / (2 : ℝ) ^ i) ≤ 8 := by
      have htele : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, ((8 : ℝ) / (2 : ℝ) ^ i) =
          8 - 8 / (2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
          rw [hIcc, Finset.sum_insert hnot, ih, pow_succ]
          ring
      rw [htele K]
      have : 0 ≤ 8 / (2 : ℝ) ^ K := by positivity
      linarith
    unfold samplingMeasure uniformMeasure
    calc
      (∑ x ∈ S, (hyperplaneCount W x : ℝ)) / (M * q ^ (n - 1))
        ≤ ((S.card : ℝ) * (2 * M / q) +
            ∑ i ∈ Finset.Icc 1 K, ((shell i).card : ℝ) * ((2 : ℝ) ^ (i + 1) * M / q)) /
            (M * q ^ (n - 1)) := div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (S.card : ℝ) * (2 * M / q) / (M * q ^ (n - 1)) +
            ∑ i ∈ Finset.Icc 1 K,
              ((shell i).card : ℝ) * ((2 : ℝ) ^ (i + 1) * M / q) / (M * q ^ (n - 1)) := by
          rw [add_div]
          congr 1
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ 2 * ((S.card : ℝ) / q ^ n) + ∑ i ∈ Finset.Icc 1 K, (q / M) * ((8 : ℝ) / (2 : ℝ) ^ i) := by
          have hfirst : (S.card : ℝ) * (2 * M / q) / (M * q ^ (n - 1)) =
              2 * ((S.card : ℝ) / q ^ n) := by rw [hqpow]; field_simp
          rw [hfirst]
          gcongr with i hi
          exact hshell_bound i hi
      _ = 2 * ((S.card : ℝ) / q ^ n) + (q / M) * ∑ i ∈ Finset.Icc 1 K, ((8 : ℝ) / (2 : ℝ) ^ i) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ((S.card : ℝ) / q ^ n) + (q / M) * 8 := by gcongr
      _ = 2 * ((S.card : ℝ) / q ^ n) + 8 * q / M := by ring

end SamplingLemma

section RazSafraTransitive

/-- A simple graph is transitive if adjacency is transitive on distinct vertices (equivalently, a
disjoint union of cliques, `main.tex:663`). -/
def IsTransitiveGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c

/-- Non-transitivity measure
$\beta(G) = \max_{(i,j) \notin E,\, i \neq j} \Pr_{k \in V}[(i,k),(j,k) \in E]$ (`main.tex:665`). -/
noncomputable def nonTransitivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let nonEdges : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  if h : nonEdges.Nonempty then
    (nonEdges.sup' h fun p ↦ (Finset.univ.filter fun k : V ↦ G.Adj p.1 k ∧ G.Adj p.2 k).card : ℝ) /
      (Fintype.card V : ℝ)
  else 0

theorem nonTransitivity_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ nonTransitivity G := by
  unfold nonTransitivity
  dsimp only
  split_ifs with hne
  · refine div_nonneg ?_ (Nat.cast_nonneg _)
    exact Finset.le_sup'_of_le _ hne.choose_spec (Nat.cast_nonneg _)
  · exact le_rfl

theorem nonTransitivity_le_of_forall {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ((Finset.univ.filter fun k : V ↦ G.Adj u k ∧ G.Adj v k).card : ℝ) ≤
        b * (Fintype.card V : ℝ)) :
    nonTransitivity G ≤ b := by
  unfold nonTransitivity
  dsimp only
  split_ifs with hne
  · have ⟨p, _⟩ := hne
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : Nonempty V := ⟨p.1⟩
      exact_mod_cast Fintype.card_pos (α := V)
    rw [div_le_iff₀ hVpos]
    refine Finset.sup'_le hne _ fun q hq ↦ ?_
    have hq' : q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hq
    refine le_trans ?_ (h q.1 q.2 hq'.1 hq'.2)
    exact le_of_eq (by congr 2; ext k; simp)
  · exact hb

theorem commonNeighbors_le_nonTransitivity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ((Finset.univ.filter fun k : V ↦ G.Adj u k ∧ G.Adj v k).card : ℝ) ≤
      nonTransitivity G * (Fintype.card V : ℝ) := by
  unfold nonTransitivity
  dsimp only
  split_ifs with hne'
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : Nonempty V := ⟨u⟩
      exact_mod_cast Fintype.card_pos (α := V)
    rw [div_mul_cancel₀ _ (ne_of_gt hVpos)]
    refine le_trans ?_ (Finset.le_sup' (b := (u, v)) _ ?_)
    · exact le_of_eq (by congr 2; ext k; simp)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hne, hnadj⟩
  · exfalso
    apply hne'
    refine ⟨(u, v), ?_⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨hne, hnadj⟩

/-- Number of undirected edges of `G` with both endpoints in `S`, counted as half the ordered
adjacent pairs in `S × S`. -/
private noncomputable def inducedEdgeCount {V : Type*} (G : SimpleGraph V)
    (S : Finset V) : ℕ :=
  (∑ u ∈ S, (@Finset.filter V (fun v ↦ G.Adj u v) (Classical.decPred _) S).card) / 2

private theorem inducedEdgeCount_even {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    Even (∑ u ∈ S, (S.filter fun v ↦ G.Adj u v).card) := by
  let H : SimpleGraph S := G.induce S
  have hsum : ∑ u ∈ S, (S.filter fun v ↦ G.Adj u v).card = ∑ u : S, H.degree u := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).1⟩)
      (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ congrArg Subtype.val h) ?_
    · rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hv).2
    · rintro ⟨v, hvS⟩ hvH
      rw [SimpleGraph.mem_neighborFinset] at hvH
      exact ⟨v, Finset.mem_filter.mpr ⟨hvS, hvH⟩, rfl⟩
  rw [hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

private theorem two_mul_inducedEdgeCount {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    2 * inducedEdgeCount G S = ∑ u ∈ S, (S.filter fun v ↦ G.Adj u v).card := by
  unfold inducedEdgeCount
  have heq : (∑ u ∈ S, (@Finset.filter V (fun v ↦ G.Adj u v) (Classical.decPred _) S).card) =
      ∑ u ∈ S, (S.filter fun v ↦ G.Adj u v).card := by
    refine Finset.sum_congr rfl fun u _ ↦ by congr 1; ext v; simp
  rw [heq]
  obtain ⟨k, hk⟩ := inducedEdgeCount_even G S
  omega

/-- Inductive core of Raz–Safra Lemma 2: when `β < 1/36`, on any subset `S ⊆ V`, we can find a
transitive subgraph `H ≤ G` supported on `S` removing at most `2 √β M |S|` undirected edges of
`G[S]`. -/
private theorem raz_safra_inductive {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hβ_lt : nonTransitivity G < 1 / 36) :
    ∀ (m : ℕ) (S : Finset V), S.card = m →
      ∃ H : SimpleGraph V, H ≤ G ∧ IsTransitiveGraph H ∧
        (∀ u v, H.Adj u v → u ∈ S ∧ v ∈ S) ∧
        ((inducedEdgeCount G S : ℝ) - (inducedEdgeCount H S : ℝ)) ≤
          2 * Real.sqrt (nonTransitivity G) * (Fintype.card V : ℝ) * (S.card : ℝ) := by
  classical
  set β : ℝ := nonTransitivity G
  set M : ℝ := (Fintype.card V : ℝ)
  set τ : ℝ := 2 * Real.sqrt β * M
  have hβ0 : 0 ≤ β := nonTransitivity_nonneg G
  have hsqrt_lt : Real.sqrt β < 1 / 6 := by
    have : Real.sqrt β < Real.sqrt (1 / 36) := Real.sqrt_lt_sqrt hβ0 hβ_lt
    have h16 : Real.sqrt (1 / 36 : ℝ) = 1 / 6 := by
      rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm
    by_cases hSempty : S = ∅
    · subst hSempty
      refine ⟨⊥, bot_le, fun _ _ _ h ↦ False.elim h, fun _ _ h ↦ False.elim h, ?_⟩
      have h0 : inducedEdgeCount G (∅ : Finset V) = 0 := by unfold inducedEdgeCount; simp
      have h0' : inducedEdgeCount (⊥ : SimpleGraph V) (∅ : Finset V) = 0 := by
        unfold inducedEdgeCount; simp
      simp [h0, h0']
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
      -- Pick a vertex `v₁ ∈ S` of minimum degree inside `S`
      let degS (u : V) : ℕ := (S.filter fun w ↦ G.Adj u w).card
      obtain ⟨v₁, hv₁S, hv₁_min⟩ := Finset.exists_min_image S degS hSne
      let d₁ : ℕ := degS v₁
      by_cases hd₁_lt : (d₁ : ℝ) < τ
      · -- Case A: remove low-degree vertex `v₁` (`< τ` edges) and recurse on `S' = S.erase v₁`
        let S' := S.erase v₁
        have hS'card : S'.card = m - 1 := by rw [Finset.card_erase_of_mem hv₁S, hSm]
        have hlt_m : m - 1 < m := by
          have : 0 < m := hSm ▸ hSne.card_pos
          omega
        obtain ⟨H, hHG, hHtr, hHsupp, hHrem⟩ := ih (m - 1) hlt_m S' hS'card
        refine ⟨H, hHG, hHtr, fun u v huv ↦ ?_, ?_⟩
        · exact ⟨Finset.mem_of_mem_erase (hHsupp u v huv).1,
            Finset.mem_of_mem_erase (hHsupp u v huv).2⟩
        · -- `inducedEdgeCount G S = inducedEdgeCount G S' + d₁` and
          -- `inducedEdgeCount H S = inducedEdgeCount H S'`
          have hG_split : inducedEdgeCount G S = inducedEdgeCount G S' + d₁ := by
            have h2G := two_mul_inducedEdgeCount G S
            have h2G' := two_mul_inducedEdgeCount G S'
            have hsum_split :
                ∑ u ∈ S, (S.filter fun w ↦ G.Adj u w).card =
                  d₁ + ∑ u ∈ S', (S.filter fun w ↦ G.Adj u w).card := by
              rw [← Finset.add_sum_erase S _ hv₁S]
            have hsum_S' :
                ∑ u ∈ S', (S.filter fun w ↦ G.Adj u w).card =
                  (∑ u ∈ S', (S'.filter fun w ↦ G.Adj u w).card) + d₁ := by
              have hterm : ∀ u ∈ S',
                  (S.filter fun w ↦ G.Adj u w).card =
                    (S'.filter fun w ↦ G.Adj u w).card + (if G.Adj u v₁ then 1 else 0) := by
                intro u hu
                have hfl : S.filter (fun w ↦ G.Adj u w) =
                    if G.Adj u v₁ then insert v₁ (S'.filter fun w ↦ G.Adj u w)
                    else S'.filter fun w ↦ G.Adj u w := by
                  ext w
                  split_ifs with hadj
                  · simp only [Finset.mem_filter, Finset.mem_insert, S', Finset.mem_erase]
                    constructor
                    · rintro ⟨hwS, huw⟩
                      by_cases h : w = v₁
                      · exact Or.inl h
                      · exact Or.inr ⟨⟨h, hwS⟩, huw⟩
                    · rintro (rfl | ⟨⟨-, hwS⟩, huw⟩)
                      · exact ⟨hv₁S, hadj⟩
                      · exact ⟨hwS, huw⟩
                  · simp only [Finset.mem_filter, S', Finset.mem_erase]
                    constructor
                    · rintro ⟨hwS, huw⟩
                      refine ⟨⟨?_, hwS⟩, huw⟩
                      rintro rfl; exact hadj huw
                    · rintro ⟨⟨-, hwS⟩, huw⟩; exact ⟨hwS, huw⟩
                rw [hfl]
                split_ifs with hadj
                · rw [Finset.card_insert_of_notMem (by simp [S'])]
                · simp
              rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
              congr 1
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              have hsym : (S'.filter fun u ↦ G.Adj u v₁) = S.filter fun w ↦ G.Adj v₁ w := by
                ext u
                simp only [S', Finset.mem_filter, Finset.mem_erase]
                constructor
                · rintro ⟨⟨-, huS⟩, huv⟩; exact ⟨huS, huv.symm⟩
                · rintro ⟨huS, hvu⟩; exact ⟨⟨(G.ne_of_adj hvu).symm, huS⟩, hvu.symm⟩
              rw [hsym]
            omega
          have hH_eq : inducedEdgeCount H S = inducedEdgeCount H S' := by
            have h2H := two_mul_inducedEdgeCount H S
            have h2H' := two_mul_inducedEdgeCount H S'
            have hv1_deg0 : (S.filter fun w ↦ H.Adj v₁ w).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro w _ hw
              exact (Finset.notMem_erase v₁ S) (hHsupp v₁ w hw).1
            have hsum_H :
                ∑ u ∈ S, (S.filter fun w ↦ H.Adj u w).card =
                  ∑ u ∈ S', (S'.filter fun w ↦ H.Adj u w).card := by
              rw [← Finset.add_sum_erase S _ hv₁S, hv1_deg0, zero_add]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              congr 1
              ext w
              simp only [S', Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hwS, huw⟩
                refine ⟨⟨fun h ↦ ?_, hwS⟩, huw⟩
                have hv := (hHsupp u w huw).2
                rw [h] at hv
                exact Finset.notMem_erase v₁ S hv
              · rintro ⟨⟨-, hwS⟩, huw⟩; exact ⟨hwS, huw⟩
            omega
          rw [hG_split, hH_eq, Nat.cast_add]
          have hScast : (S.card : ℝ) = (S'.card : ℝ) + 1 := by
            have : S.card = S'.card + 1 := by rw [Finset.card_erase_of_mem hv₁S]; omega
            exact_mod_cast this
          rw [hScast]
          linarith
      · -- Case B: every `u ∈ S` has `degS u ≥ d₁ ≥ τ`. Extract cluster `C₁ = {v₁} ∪ N_S(v₁)`.
        push Not at hd₁_lt
        let C₁ : Finset V := insert v₁ (S.filter fun w ↦ G.Adj v₁ w)
        have hC₁_sub : C₁ ⊆ S := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hv₁S
          · exact (Finset.mem_filter.mp hu').1
        have hv₁_notN : v₁ ∉ S.filter (fun w ↦ G.Adj v₁ w) := by simp
        have hC₁_card : C₁.card = d₁ + 1 := by
          rw [Finset.card_insert_of_notMem hv₁_notN]
        let S' : Finset V := S \ C₁
        have hS'_card : S'.card = m - C₁.card := by
          rw [Finset.card_sdiff_of_subset hC₁_sub, hSm]
        have hlt_m : m - C₁.card < m := by
          have : 0 < C₁.card := by omega
          have : C₁.card ≤ m := hSm ▸ Finset.card_le_card hC₁_sub
          omega
        -- Cross-degree `b(u)` of `u ∈ C₁` into `S'`
        let b (u : V) : ℕ := (S'.filter fun w ↦ G.Adj u w).card
        -- Bound 1: total cross-edges `B := ∑ u ∈ C₁, b u ≤ β * M^2`
        have hB_le : (∑ u ∈ C₁, (b u : ℝ)) ≤ β * M ^ 2 := by
          have hswap : ∑ u ∈ C₁, (b u : ℝ) =
              ∑ w ∈ S', ((C₁.filter fun u ↦ G.Adj u w).card : ℝ) := by
            have hL : ∀ u : V, (b u : ℝ) = ∑ w ∈ S', if G.Adj u w then (1 : ℝ) else 0 := fun u ↦ by
              simp only [b, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
                Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            have hR : ∀ w : V, ((C₁.filter fun u ↦ G.Adj u w).card : ℝ) =
                ∑ u ∈ C₁, if G.Adj u w then (1 : ℝ) else 0 := fun w ↦ by
              simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
                Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            simp_rw [hL, hR]
            exact Finset.sum_comm
          rw [hswap]
          have hw_le : ∀ w ∈ S', ((C₁.filter fun u ↦ G.Adj u w).card : ℝ) ≤ β * M := by
            intro w hw
            have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
            have hw_notC : w ∉ C₁ := (Finset.mem_sdiff.mp hw).2
            have hne : v₁ ≠ w := fun h ↦ hw_notC (h ▸ Finset.mem_insert_self v₁ _)
            have hnadj : ¬ G.Adj v₁ w := fun h ↦
              hw_notC (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwS, h⟩))
            have hsub : C₁.filter (fun u ↦ G.Adj u w) ⊆
                Finset.univ.filter fun u : V ↦ G.Adj v₁ u ∧ G.Adj w u := by
              intro u hu
              have huC := (Finset.mem_filter.mp hu).1
              have huw := (Finset.mem_filter.mp hu).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, huw.symm⟩
              rcases Finset.mem_insert.mp huC with rfl | huN
              · exact False.elim (hnadj huw)
              · exact (Finset.mem_filter.mp huN).2
            have hle : ((C₁.filter fun u ↦ G.Adj u w).card : ℝ) ≤
                ((Finset.univ.filter fun u : V ↦ G.Adj v₁ u ∧ G.Adj w u).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            exact hle.trans (commonNeighbors_le_nonTransitivity G hne hnadj)
          calc
            ∑ w ∈ S', ((C₁.filter fun u ↦ G.Adj u w).card : ℝ)
              ≤ ∑ _w ∈ S', (β * M) := Finset.sum_le_sum hw_le
            _ = (S'.card : ℝ) * (β * M) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ M * (β * M) := by
                have hleM : (S'.card : ℝ) ≤ M := Nat.cast_le.mpr (Finset.card_le_univ S')
                exact mul_le_mul_of_nonneg_right hleM (mul_nonneg hβ0 (Nat.cast_nonneg _))
            _ = β * M ^ 2 := by ring
        -- Bound 2: `K₁ := {u ∈ C₁ | b u < (d₁ - β * M) / 2}` is a clique in `G`!
        let K₁ : Finset V := C₁.filter fun u ↦ (b u : ℝ) < ((d₁ : ℝ) - β * M) / 2
        have hK₁_clique : ∀ u ∈ K₁, ∀ w ∈ K₁, u ≠ w → G.Adj u w := by
          intro u hu w hw huw
          by_contra hnadj
          have huC : u ∈ C₁ := (Finset.mem_filter.mp hu).1
          have hwC : w ∈ C₁ := (Finset.mem_filter.mp hw).1
          have hbu : (b u : ℝ) < ((d₁ : ℝ) - β * M) / 2 := (Finset.mem_filter.mp hu).2
          have hbw : (b w : ℝ) < ((d₁ : ℝ) - β * M) / 2 := (Finset.mem_filter.mp hw).2
          let Nu : Finset V := C₁.filter fun z ↦ G.Adj u z
          let Nw : Finset V := C₁.filter fun z ↦ G.Adj w z
          -- `Nu.card + b u = degS u ≥ d₁`
          have hNu_ge : d₁ ≤ Nu.card + b u := by
            have hmin : d₁ ≤ degS u := hv₁_min u (hC₁_sub huC)
            have hpart : S.filter (fun z ↦ G.Adj u z) = Nu ∪ (S'.filter fun z ↦ G.Adj u z) := by
              ext z
              simp only [Nu, S', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
              constructor
              · rintro ⟨hzS, huz⟩
                by_cases hzC : z ∈ C₁
                · exact Or.inl ⟨hzC, huz⟩
                · exact Or.inr ⟨⟨hzS, hzC⟩, huz⟩
              · rintro (⟨hzC, huz⟩ | ⟨⟨hzS, -⟩, huz⟩)
                · exact ⟨hC₁_sub hzC, huz⟩
                · exact ⟨hzS, huz⟩
            have hle_u : degS u ≤ Nu.card + b u := by
              simp only [degS, b, hpart]; exact Finset.card_union_le _ _
            omega
          have hNw_ge : d₁ ≤ Nw.card + b w := by
            have hmin : d₁ ≤ degS w := hv₁_min w (hC₁_sub hwC)
            have hpart : S.filter (fun z ↦ G.Adj w z) = Nw ∪ (S'.filter fun z ↦ G.Adj w z) := by
              ext z
              simp only [Nw, S', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
              constructor
              · rintro ⟨hzS, hwz⟩
                by_cases hzC : z ∈ C₁
                · exact Or.inl ⟨hzC, hwz⟩
                · exact Or.inr ⟨⟨hzS, hzC⟩, hwz⟩
              · rintro (⟨hzC, hwz⟩ | ⟨⟨hzS, -⟩, hwz⟩)
                · exact ⟨hC₁_sub hzC, hwz⟩
                · exact ⟨hzS, hwz⟩
            have hle_w : degS w ≤ Nw.card + b w := by
              simp only [degS, b, hpart]; exact Finset.card_union_le _ _
            omega
          have hunion_le : (Nu ∪ Nw).card ≤ d₁ - 1 := by
            have hsub : Nu ∪ Nw ⊆ (C₁.erase u).erase w := by
              intro z hz
              simp only [Finset.mem_erase]
              rcases Finset.mem_union.mp hz with hzu | hzw
              · have hzC := (Finset.mem_filter.mp hzu).1
                have huz := (Finset.mem_filter.mp hzu).2
                refine ⟨fun h ↦ hnadj (h ▸ huz), (G.ne_of_adj huz).symm, hzC⟩
              · have hzC := (Finset.mem_filter.mp hzw).1
                have hwz := (Finset.mem_filter.mp hzw).2
                refine ⟨(G.ne_of_adj hwz).symm, fun h ↦ hnadj (h ▸ hwz).symm, hzC⟩
            have hle := Finset.card_le_card hsub
            have hcard_er : ((C₁.erase u).erase w).card = d₁ - 1 := by
              have hw_er : w ∈ C₁.erase u := Finset.mem_erase.mpr ⟨huw.symm, hwC⟩
              rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem huC, hC₁_card]
              omega
            omega
          have hinter_le : ((Nu ∩ Nw).card : ℝ) ≤ β * M := by
            have hsub : Nu ∩ Nw ⊆ Finset.univ.filter fun z : V ↦ G.Adj u z ∧ G.Adj w z := by
              intro z hz
              have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
            have hle : ((Nu ∩ Nw).card : ℝ) ≤
                ((Finset.univ.filter fun z : V ↦ G.Adj u z ∧ G.Adj w z).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
            exact hle.trans (commonNeighbors_le_nonTransitivity G huw hnadj)
          have hie := Finset.card_union_add_card_inter Nu Nw
          have hieR : ((Nu ∪ Nw).card : ℝ) + ((Nu ∩ Nw).card : ℝ) =
              (Nu.card : ℝ) + (Nw.card : ℝ) := by exact_mod_cast hie
          have hNuR : (d₁ : ℝ) ≤ (Nu.card : ℝ) + (b u : ℝ) := by exact_mod_cast hNu_ge
          have hNwR : (d₁ : ℝ) ≤ (Nw.card : ℝ) + (b w : ℝ) := by exact_mod_cast hNw_ge
          have hunionR : ((Nu ∪ Nw).card : ℝ) ≤ (d₁ : ℝ) - 1 := by
            by_cases hd0 : d₁ = 0
            · exfalso
              have hMpos' : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₁⟩)
              have hτ0 : τ ≤ 0 := by rw [hd0, Nat.cast_zero] at hd₁_lt; exact hd₁_lt
              have hsq0 : Real.sqrt β = 0 := by
                have hnn : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
                simp only [τ] at hτ0
                nlinarith
              have hβeq0 : β = 0 := by
                have h := congrArg (· ^ 2) hsq0
                rwa [Real.sq_sqrt hβ0, zero_pow (by norm_num)] at h
              rw [hd0, hβeq0, Nat.cast_zero, zero_mul, sub_zero, zero_div] at hbu
              linarith [Nat.cast_nonneg (α := ℝ) (b u)]
            · have : (1 : ℕ) ≤ d₁ := Nat.pos_of_ne_zero hd0
              have hcast : ((Nu ∪ Nw).card : ℝ) ≤ ((d₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hunion_le
              rwa [Nat.cast_sub this, Nat.cast_one] at hcast
          linarith
        -- Recurse on `S' = S \ C₁`
        obtain ⟨H', hH'G, hH'tr, hH'supp, hH'rem⟩ := ih (m - C₁.card) hlt_m S' hS'_card
        -- Combine `H'` with the clique on `K₁`
        let HK : SimpleGraph V :=
          { Adj := fun u w ↦ (u ∈ K₁ ∧ w ∈ K₁ ∧ u ≠ w) ∨ H'.Adj u w
            symm := ⟨fun u w h ↦ by
              rcases h with ⟨hu, hw, hne⟩ | h'
              · exact Or.inl ⟨hw, hu, hne.symm⟩
              · exact Or.inr h'.symm⟩
            loopless := ⟨fun u h ↦ by
              rcases h with ⟨-, -, hne⟩ | h'
              · exact hne rfl
              · exact H'.ne_of_adj h' rfl⟩ }
        have hK₁_disj : Disjoint K₁ S' :=
          Finset.disjoint_sdiff.mono_left (Finset.filter_subset _ C₁)
        have hHK_le : HK ≤ G := fun u w h ↦ by
          rcases h with ⟨hu, hw, hne⟩ | h'
          · exact hK₁_clique u hu w hw hne
          · exact hH'G h'
        have hHK_tr : IsTransitiveGraph HK := by
          intro a b c hab hbc hac
          rcases hab with ⟨ha, hb, -⟩ | hab' <;> rcases hbc with ⟨hb2, hc, -⟩ | hbc'
          · exact Or.inl ⟨ha, hc, hac⟩
          · exact False.elim (Finset.disjoint_left.mp hK₁_disj hb (hH'supp b c hbc').1)
          · exact False.elim (Finset.disjoint_left.mp hK₁_disj hb2 (hH'supp a b hab').2)
          · exact Or.inr (hH'tr a b c hab' hbc' hac)
        have hHK_supp : ∀ u w, HK.Adj u w → u ∈ S ∧ w ∈ S := fun u w h ↦ by
          rcases h with ⟨hu, hw, -⟩ | h'
          · exact ⟨hC₁_sub (Finset.mem_filter.mp hu).1, hC₁_sub (Finset.mem_filter.mp hw).1⟩
          · exact ⟨(Finset.mem_sdiff.mp (hH'supp u w h').1).1,
              (Finset.mem_sdiff.mp (hH'supp u w h').2).1⟩
        refine ⟨HK, hHK_le, hHK_tr, hHK_supp, ?_⟩
        -- Edge accounting: removed edges in `G[S] \ HK[S]` decompose into
        -- (1) `G[S'] \ H'[S']`, (2) cross-edges `C₁ ↔ S'`, (3) `C₁`-edges incident to `C₁ \ K₁`
        have hdiff_le :
            (inducedEdgeCount G S : ℝ) - (inducedEdgeCount HK S : ℝ) ≤
              ((inducedEdgeCount G S' : ℝ) - (inducedEdgeCount H' S' : ℝ)) +
                (∑ u ∈ C₁, (b u : ℝ)) + (((C₁ \ K₁).card : ℝ) * (d₁ : ℝ)) := by
          -- Count ordered adjacent pairs (`2 * inducedEdgeCount`)
          have h2G := two_mul_inducedEdgeCount G S
          have h2G' := two_mul_inducedEdgeCount G S'
          have h2HK := two_mul_inducedEdgeCount HK S
          have h2H' := two_mul_inducedEdgeCount H' S'
          -- Split `∑ u ∈ S, deg_{G[S]}(u)` over `u ∈ C₁` and `u ∈ S'`
          have hS_union : C₁ ∪ S' = S := Finset.union_sdiff_of_subset hC₁_sub
          have hC₁_disj : Disjoint C₁ S' := Finset.disjoint_sdiff
          have hG_part :
              ∑ u ∈ S, (S.filter fun w ↦ G.Adj u w).card =
                (∑ u ∈ S', (S'.filter fun w ↦ G.Adj u w).card) +
                2 * (∑ u ∈ C₁, b u) +
                (∑ u ∈ C₁, (C₁.filter fun w ↦ G.Adj u w).card) := by
            have hsplit : ∑ u ∈ S, (S.filter fun w ↦ G.Adj u w).card =
                (∑ u ∈ C₁, (S.filter fun w ↦ G.Adj u w).card) +
                (∑ u ∈ S', (S.filter fun w ↦ G.Adj u w).card) := by
              rw [← Finset.sum_union hC₁_disj, hS_union]
            rw [hsplit]
            have hS'_term : ∀ u ∈ S',
                (S.filter fun w ↦ G.Adj u w).card =
                  (S'.filter fun w ↦ G.Adj u w).card + (C₁.filter fun w ↦ G.Adj u w).card := by
              intro u _
              rw [← hS_union, Finset.filter_union,
                Finset.card_union_of_disjoint (hC₁_disj.mono (Finset.filter_subset _ _)
                  (Finset.filter_subset _ _)), add_comm]
            have hC₁_term : ∀ u ∈ C₁,
                (S.filter fun w ↦ G.Adj u w).card =
                  (C₁.filter fun w ↦ G.Adj u w).card + b u := by
              intro u _
              simp only [b]
              rw [← hS_union, Finset.filter_union,
                Finset.card_union_of_disjoint (hC₁_disj.mono (Finset.filter_subset _ _)
                  (Finset.filter_subset _ _))]
            have hcross_sym : ∑ u ∈ S', (C₁.filter fun w ↦ G.Adj u w).card = ∑ u ∈ C₁, b u := by
              have hL : ∀ u : V, (C₁.filter fun w ↦ G.Adj u w).card =
                  ∑ w ∈ C₁, if G.Adj u w then 1 else 0 := fun u ↦ by
                simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
              have hR : ∀ w : V, b w = ∑ u ∈ S', if G.Adj w u then 1 else 0 := fun w ↦ by
                simp only [b, Finset.card_eq_sum_ones, Finset.sum_filter]
              simp_rw [hL, hR]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases h : G.Adj u w
              · simp [h, h.symm]
              · have h' : ¬ G.Adj w u := fun hwu ↦ h hwu.symm
                simp [h, h']
            rw [Finset.sum_congr rfl hS'_term, Finset.sum_add_distrib, hcross_sym,
              Finset.sum_congr rfl hC₁_term, Finset.sum_add_distrib]
            omega
          have hHK_part :
              ∑ u ∈ S, (S.filter fun w ↦ HK.Adj u w).card =
                (∑ u ∈ S', (S'.filter fun w ↦ H'.Adj u w).card) +
                (∑ u ∈ K₁, (K₁.filter fun w ↦ G.Adj u w).card) := by
            have hsplit : ∑ u ∈ S, (S.filter fun w ↦ HK.Adj u w).card =
                (∑ u ∈ S', (S.filter fun w ↦ HK.Adj u w).card) +
                (∑ u ∈ C₁, (S.filter fun w ↦ HK.Adj u w).card) := by
              rw [add_comm, ← Finset.sum_union hC₁_disj, hS_union]
            rw [hsplit]
            congr 1
            · refine Finset.sum_congr rfl fun u hu ↦ ?_
              congr 1; ext w
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hwS, huw⟩
                rcases huw with ⟨huK, -, -⟩ | h'
                · exact False.elim (Finset.disjoint_left.mp hK₁_disj huK hu)
                · exact ⟨(hH'supp u w h').2, h'⟩
              · rintro ⟨hwS', h'⟩
                exact ⟨(Finset.mem_sdiff.mp hwS').1, Or.inr h'⟩
            · have hC₁_split : C₁ = K₁ ∪ (C₁ \ K₁) :=
                (Finset.union_sdiff_of_subset (Finset.filter_subset _ C₁)).symm
              have hsplitC : ∑ u ∈ C₁, (S.filter fun w ↦ HK.Adj u w).card =
                  (∑ u ∈ K₁, (S.filter fun w ↦ HK.Adj u w).card) +
                  (∑ u ∈ C₁ \ K₁, (S.filter fun w ↦ HK.Adj u w).card) := by
                rw [← Finset.sum_union Finset.disjoint_sdiff, ← hC₁_split]
              rw [hsplitC]
              have hrem0 : ∑ u ∈ C₁ \ K₁, (S.filter fun w ↦ HK.Adj u w).card = 0 := by
                refine Finset.sum_eq_zero fun u hu ↦ ?_
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro w _ huw
                rcases huw with ⟨huK, -, -⟩ | h'
                · exact (Finset.mem_sdiff.mp hu).2 huK
                · exact Finset.disjoint_left.mp hC₁_disj
                    (Finset.mem_sdiff.mp hu).1 (hH'supp u w h').1
              rw [hrem0, add_zero]
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              congr 1; ext w
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨-, huw⟩
                rcases huw with ⟨-, hwK, hne⟩ | h'
                · exact ⟨hwK, hK₁_clique u hu w hwK hne⟩
                · exact False.elim (Finset.disjoint_left.mp hK₁_disj hu (hH'supp u w h').1)
              · rintro ⟨hwK, hadj⟩
                exact ⟨hC₁_sub (Finset.mem_filter.mp hwK).1, Or.inl ⟨hu, hwK, G.ne_of_adj hadj⟩⟩
          -- Bound `∑ u ∈ C₁, deg_{C₁}(u) - ∑ u ∈ K₁, deg_{K₁}(u) ≤ 2 * |C₁ \ K₁| * d₁`
          have hC₁_diff :
              ∑ u ∈ C₁, (C₁.filter fun w ↦ G.Adj u w).card ≤
                (∑ u ∈ K₁, (K₁.filter fun w ↦ G.Adj u w).card) + 2 * ((C₁ \ K₁).card * d₁) := by
            have hC₁_split : C₁ = K₁ ∪ (C₁ \ K₁) :=
              (Finset.union_sdiff_of_subset (Finset.filter_subset _ C₁)).symm
            have hsplitC : ∑ u ∈ C₁, (C₁.filter fun w ↦ G.Adj u w).card =
                (∑ u ∈ K₁, (C₁.filter fun w ↦ G.Adj u w).card) +
                (∑ u ∈ C₁ \ K₁, (C₁.filter fun w ↦ G.Adj u w).card) := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, ← hC₁_split]
            rw [hsplitC]
            have hK₁_term : ∀ u ∈ K₁,
                (C₁.filter fun w ↦ G.Adj u w).card =
                  (K₁.filter fun w ↦ G.Adj u w).card +
                    ((C₁ \ K₁).filter fun w ↦ G.Adj u w).card := by
              intro u _
              conv_lhs => rw [hC₁_split]
              rw [Finset.filter_union,
                Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
                  (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
            have hcross_K :
                ∑ u ∈ K₁, ((C₁ \ K₁).filter fun w ↦ G.Adj u w).card ≤ (C₁ \ K₁).card * d₁ := by
              have hswap :
                  ∑ u ∈ K₁, ((C₁ \ K₁).filter fun w ↦ G.Adj u w).card =
                    ∑ w ∈ C₁ \ K₁, (K₁.filter fun u ↦ G.Adj w u).card := by
                have hL : ∀ u : V, ((C₁ \ K₁).filter fun w ↦ G.Adj u w).card =
                    ∑ w ∈ C₁ \ K₁, if G.Adj u w then 1 else 0 := fun u ↦ by
                  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
                have hR : ∀ w : V, (K₁.filter fun u ↦ G.Adj w u).card =
                    ∑ u ∈ K₁, if G.Adj w u then 1 else 0 := fun w ↦ by
                  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
                simp_rw [hL, hR]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
                by_cases h : G.Adj u w
                · simp [h, h.symm]
                · have h' : ¬ G.Adj w u := fun hwu ↦ h hwu.symm
                  simp [h, h']
              rw [hswap]
              calc
                ∑ w ∈ C₁ \ K₁, (K₁.filter fun u ↦ G.Adj w u).card
                  ≤ ∑ _w ∈ C₁ \ K₁, d₁ := by
                    refine Finset.sum_le_sum fun w hw ↦ ?_
                    have hwC : w ∈ C₁ := (Finset.mem_sdiff.mp hw).1
                    have hsub : K₁.filter (fun u ↦ G.Adj w u) ⊆ C₁.erase w := by
                      intro u hu
                      have huK := (Finset.mem_filter.mp hu).1
                      have hwu := (Finset.mem_filter.mp hu).2
                      exact Finset.mem_erase.mpr
                        ⟨(G.ne_of_adj hwu).symm, (Finset.mem_filter.mp huK).1⟩
                    calc
                      (K₁.filter fun u ↦ G.Adj w u).card ≤ (C₁.erase w).card :=
                        Finset.card_le_card hsub
                      _ = d₁ := by rw [Finset.card_erase_of_mem hwC, hC₁_card]; omega
                _ = (C₁ \ K₁).card * d₁ := by rw [Finset.sum_const, smul_eq_mul]
            have hrem_le :
                ∑ u ∈ C₁ \ K₁, (C₁.filter fun w ↦ G.Adj u w).card ≤ (C₁ \ K₁).card * d₁ := by
              calc
                ∑ u ∈ C₁ \ K₁, (C₁.filter fun w ↦ G.Adj u w).card
                  ≤ ∑ _u ∈ C₁ \ K₁, d₁ := by
                    refine Finset.sum_le_sum fun u hu ↦ ?_
                    have huC : u ∈ C₁ := (Finset.mem_sdiff.mp hu).1
                    have hsub : C₁.filter (fun w ↦ G.Adj u w) ⊆ C₁.erase u := by
                      intro w hw
                      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm,
                        (Finset.mem_filter.mp hw).1⟩
                    calc
                      (C₁.filter fun w ↦ G.Adj u w).card ≤ (C₁.erase u).card :=
                        Finset.card_le_card hsub
                      _ = d₁ := by rw [Finset.card_erase_of_mem huC, hC₁_card]; omega
                _ = (C₁ \ K₁).card * d₁ := by rw [Finset.sum_const, smul_eq_mul]
            rw [Finset.sum_congr rfl hK₁_term, Finset.sum_add_distrib]
            omega
          have hnat : 2 * inducedEdgeCount G S + 2 * inducedEdgeCount H' S' ≤
              2 * inducedEdgeCount HK S + 2 * inducedEdgeCount G S' +
                2 * (∑ u ∈ C₁, b u) + 2 * ((C₁ \ K₁).card * d₁) := by omega
          have hnat' : inducedEdgeCount G S + inducedEdgeCount H' S' ≤
              inducedEdgeCount HK S + inducedEdgeCount G S' +
                (∑ u ∈ C₁, b u) + (C₁ \ K₁).card * d₁ := by omega
          have hcast : ((inducedEdgeCount G S : ℝ) + (inducedEdgeCount H' S' : ℝ)) ≤
              (inducedEdgeCount HK S : ℝ) + (inducedEdgeCount G S' : ℝ) +
                (∑ u ∈ C₁, (b u : ℝ)) + ((C₁ \ K₁).card : ℝ) * (d₁ : ℝ) := by
            exact_mod_cast hnat'
          linarith
        -- Bound 3: `B + |C₁ \ K₁| * d₁ ≤ τ * |C₁|`
        have hstep_le : (∑ u ∈ C₁, (b u : ℝ)) + ((C₁ \ K₁).card : ℝ) * (d₁ : ℝ) ≤
            τ * (C₁.card : ℝ) := by
          have hτ0 : 0 ≤ τ := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg β))
            (Nat.cast_nonneg _)
          by_cases hβ0_eq : β = 0
          · have hB0 : ∑ u ∈ C₁, (b u : ℝ) ≤ 0 := by simpa [hβ0_eq] using hB_le
            have hB_eq0 : ∀ u ∈ C₁, b u = 0 := fun u hu ↦ by
              have hle : (b u : ℝ) ≤ ∑ w ∈ C₁, (b w : ℝ) :=
                Finset.single_le_sum (f := fun w ↦ (b w : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hu
              have : (b u : ℝ) = 0 := le_antisymm (hle.trans hB0) (Nat.cast_nonneg _)
              exact_mod_cast this
            by_cases hd0 : d₁ = 0
            · have hsum0 : ∑ u ∈ C₁, (b u : ℝ) = 0 := by
                refine Finset.sum_eq_zero fun u hu ↦ ?_; rw [hB_eq0 u hu, Nat.cast_zero]
              rw [hsum0, hd0, Nat.cast_zero, mul_zero, add_zero]
              exact mul_nonneg hτ0 (Nat.cast_nonneg _)
            · have hC₁_eq_K₁ : C₁ \ K₁ = ∅ := by
                rw [Finset.sdiff_eq_empty_iff_subset]
                intro u hu
                refine Finset.mem_filter.mpr ⟨hu, ?_⟩
                rw [hB_eq0 u hu, hβ0_eq]
                simp only [zero_mul, sub_zero, Nat.cast_zero]
                have hdpos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
                linarith
              have hsum0 : ∑ u ∈ C₁, (b u : ℝ) = 0 := by
                refine Finset.sum_eq_zero fun u hu ↦ ?_; rw [hB_eq0 u hu, Nat.cast_zero]
              rw [hC₁_eq_K₁, hsum0, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
              exact mul_nonneg hτ0 (Nat.cast_nonneg _)
          · have hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ0_eq)
            have hMpos : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₁⟩)
            have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβpos
            have hτ_pos : 0 < τ := mul_pos (mul_pos (by norm_num) hsqrt_pos) hMpos
            have hβM_le : β * M ≤ (d₁ : ℝ) / 12 := by
              have h1 : β * M = (Real.sqrt β / 2) * τ := by
                simp only [τ]
                have : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0
                nlinarith
              nlinarith
            have hden_ge : (11 / 12 : ℝ) * (d₁ : ℝ) ≤ (d₁ : ℝ) - β * M := by linarith
            -- `|C₁ \ K₁| * ((d₁ - β M) / 2) ≤ B`
            have hrem_mul : ((C₁ \ K₁).card : ℝ) * (((d₁ : ℝ) - β * M) / 2) ≤
                ∑ u ∈ C₁, (b u : ℝ) := by
              calc
                ((C₁ \ K₁).card : ℝ) * (((d₁ : ℝ) - β * M) / 2)
                  = ∑ _u ∈ C₁ \ K₁, (((d₁ : ℝ) - β * M) / 2) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ u ∈ C₁ \ K₁, (b u : ℝ) := by
                    refine Finset.sum_le_sum fun u hu ↦ ?_
                    have huC := (Finset.mem_sdiff.mp hu).1
                    have huK := (Finset.mem_sdiff.mp hu).2
                    simp only [K₁, Finset.mem_filter, huC, true_and, not_lt] at huK
                    exact huK
                _ ≤ ∑ u ∈ C₁, (b u : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                      (fun _ _ _ ↦ Nat.cast_nonneg _)
            -- Hence `|C₁ \ K₁| * d₁ ≤ (24 / 11) * B ≤ 3 * B`
            have hrem_d : ((C₁ \ K₁).card : ℝ) * (d₁ : ℝ) ≤ 3 * (∑ u ∈ C₁, (b u : ℝ)) := by
              have h1 : (11 / 24 : ℝ) * (((C₁ \ K₁).card : ℝ) * (d₁ : ℝ)) ≤
                  ((C₁ \ K₁).card : ℝ) * (((d₁ : ℝ) - β * M) / 2) := by
                have hcard0 : (0 : ℝ) ≤ ((C₁ \ K₁).card : ℝ) := Nat.cast_nonneg _
                nlinarith
              have hB_nn : 0 ≤ ∑ u ∈ C₁, (b u : ℝ) :=
                Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
              linarith
            have h4β : 4 * (β * M ^ 2) = τ * τ := by
              have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0
              calc
                4 * (β * M ^ 2) = 4 * ((Real.sqrt β * Real.sqrt β) * M ^ 2) := by rw [hsq]
                _ = (2 * Real.sqrt β * M) * (2 * Real.sqrt β * M) := by ring
            have hC₁_ge : (d₁ : ℝ) ≤ (C₁.card : ℝ) := by
              have : d₁ ≤ C₁.card := by omega
              exact_mod_cast this
            calc
              (∑ u ∈ C₁, (b u : ℝ)) + ((C₁ \ K₁).card : ℝ) * (d₁ : ℝ)
                ≤ 4 * (∑ u ∈ C₁, (b u : ℝ)) := by linarith
              _ ≤ 4 * (β * M ^ 2) := by linarith
              _ = τ * τ := h4β
              _ ≤ τ * (d₁ : ℝ) := mul_le_mul_of_nonneg_left hd₁_lt hτ_pos.le
              _ ≤ τ * (C₁.card : ℝ) := mul_le_mul_of_nonneg_left hC₁_ge hτ_pos.le
        have hScard_eq : (S.card : ℝ) = (S'.card : ℝ) + (C₁.card : ℝ) := by
          have h1 : S'.card + C₁.card = S.card := by
            rw [Finset.card_sdiff_of_subset hC₁_sub]
            exact Nat.sub_add_cancel (Finset.card_le_card hC₁_sub)
          exact_mod_cast h1.symm
        calc
          (inducedEdgeCount G S : ℝ) - (inducedEdgeCount HK S : ℝ)
            ≤ ((inducedEdgeCount G S' : ℝ) - (inducedEdgeCount H' S' : ℝ)) +
                ((∑ u ∈ C₁, (b u : ℝ)) + ((C₁ \ K₁).card : ℝ) * (d₁ : ℝ)) := by linarith
          _ ≤ τ * (S'.card : ℝ) + τ * (C₁.card : ℝ) := add_le_add hH'rem hstep_le
          _ = τ * (S.card : ℝ) := by rw [hScard_eq]; ring

/-- **Lemma 3.4 (Raz–Safra Transitive Subgraph)** (`lm: transitive subgraph`, Raz–Safra 1997
Lemma 2, `main.tex:668-670`):
Every finite simple graph `G` on `V` can be made transitive by removing at most
`3 * √(β(G)) * |V|^2` undirected edges. -/
theorem raz_safra_transitive_subgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ H : SimpleGraph V, H ≤ G ∧ IsTransitiveGraph H ∧
      ∀ [DecidableRel H.Adj],
        ((G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)) ≤
          3 * Real.sqrt (nonTransitivity G) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hfull_eq : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      inducedEdgeCount K Finset.univ = K.edgeFinset.card := fun K _ ↦ by
    have h2 := two_mul_inducedEdgeCount K Finset.univ
    have hdeg : ∑ u : V, (Finset.univ.filter fun v : V ↦ K.Adj u v).card =
        ∑ u : V, K.degree u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg, SimpleGraph.sum_degrees_eq_twice_card_edges] at h2
    omega
  by_cases hβ : nonTransitivity G < 1 / 36
  · obtain ⟨H, hHG, hHtr, -, hrem⟩ :=
      raz_safra_inductive G hβ (Fintype.card V) Finset.univ Finset.card_univ
    refine ⟨H, hHG, hHtr, ?_⟩
    intro _
    rw [← hfull_eq G, ← hfull_eq H]
    rw [Finset.card_univ] at hrem
    have hnonneg : 0 ≤ Real.sqrt (nonTransitivity G) * (Fintype.card V : ℝ) ^ 2 := by positivity
    linarith [show 2 * Real.sqrt (nonTransitivity G) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) =
      2 * Real.sqrt (nonTransitivity G) * (Fintype.card V : ℝ) ^ 2 by ring]
  · push Not at hβ
    refine ⟨⊥, bot_le, fun _ _ _ h ↦ False.elim h, ?_⟩
    intro _
    have hG_le : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
      have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G
      have hle : ∑ u : V, G.degree u ≤ Fintype.card V * Fintype.card V := by
        calc
          ∑ u : V, G.degree u ≤ ∑ _u : V, Fintype.card V :=
            Finset.sum_le_sum fun u _ ↦ by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_univ _
          _ = Fintype.card V * Fintype.card V := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hnat : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by omega
      have hcast : (2 : ℝ) * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have : (2 : ℝ) * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
          exact_mod_cast hnat
        linarith [sq (Fintype.card V : ℝ)]
      linarith
    have hsqrt_ge : (1 / 6 : ℝ) ≤ Real.sqrt (nonTransitivity G) := by
      have h1 : Real.sqrt (1 / 36 : ℝ) ≤ Real.sqrt (nonTransitivity G) := Real.sqrt_le_sqrt hβ
      have h16 : Real.sqrt (1 / 36 : ℝ) = 1 / 6 := by
        rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hsq0 : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
    have hbot_nn : (0 : ℝ) ≤ (((⊥ : SimpleGraph V).edgeFinset).card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Any transitive graph `H` on a finite vertex set `V` contains a clique `K` with
`2 * #H.edgeFinset ≤ K.card * |V|` (`main.tex:752-754`). -/
theorem exists_large_clique_of_transitive {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hH : IsTransitiveGraph H) :
    ∃ K : Finset V, (∀ u ∈ K, ∀ w ∈ K, u ≠ w → H.Adj u w) ∧
      2 * H.edgeFinset.card ≤ K.card * Fintype.card V := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
      (fun u ↦ H.degree u) Finset.univ_nonempty
    let K : Finset V := insert v (H.neighborFinset v)
    refine ⟨K, ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha' | ha' <;>
      rcases Finset.mem_insert.mp hb with hb' | hb'
      · exact False.elim (hab (ha'.trans hb'.symm))
      · rw [ha']; exact (SimpleGraph.mem_neighborFinset H v b).mp hb'
      · rw [hb']; exact ((SimpleGraph.mem_neighborFinset H v a).mp ha').symm
      · exact hH a v b ((SimpleGraph.mem_neighborFinset H v a).mp ha').symm
          ((SimpleGraph.mem_neighborFinset H v b).mp hb') hab
    · have hK_card : K.card = H.degree v + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
          SimpleGraph.card_neighborFinset_eq_degree]
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
      calc
        ∑ u : V, H.degree u ≤ ∑ _u : V, K.card :=
          Finset.sum_le_sum fun u _ ↦ by
            have := hv_max u (Finset.mem_univ u)
            omega
        _ = K.card * Fintype.card V := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    refine ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), ?_⟩
    have h0 : H.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e using Sym2.ind with
      | _ a _ => exact hEmpty.false a
    simp [h0]

end RazSafraTransitive

end Papers.arxiv_2605_22813
