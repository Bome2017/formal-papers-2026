module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Shreya Nasa, Cameron
   Seth, "Testing the Independent Set Property in Hypergraphs", arXiv:2607.13011,
   https://arxiv.org/abs/2607.13011. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Standard Averaging Bound

Core definitions for testing the `ρ`-independent set property in `q`-uniform hypergraphs
(`TauCeti.UniformHypergraph q V`), following Section 1 and Section 2.1 of
Grigorescu–Nasa–Seth (`arXiv:2607.13011`), together with the standard averaging bound
(Proposition 1, `main.tex:305-320`).

## Main definitions

* `Papers.arxiv_2607_13011.HasRhoIndepSet`: a `q`-uniform hypergraph on `n` vertices has an
  independent set of size at least `ρ n`.
* `Papers.arxiv_2607_13011.IsFarFromRhoIndep`: at least `ε n^q` edges must be removed from `H`
  to obtain a subhypergraph satisfying `HasRhoIndepSet`.
* `Papers.arxiv_2607_13011.sampleAcceptProb`: acceptance probability of a vertex-sampling tester
  drawing a uniform `s`-element vertex subset without replacement and inspecting `H[S]`.
* `Papers.arxiv_2607_13011.IsRhoIndepTester`: bounded-error `ε`-tester for the `ρ`-independent
  set property with acceptance thresholds `δ > γ > 0`.

## Main results

* `Papers.arxiv_2607_13011.isFarFromRhoIndep_iff_forall_induce`: equivalence between the
  edge-removal distance definition and every `≥ ρ n` subset inducing at least `ε n^q` edges.
* `Papers.arxiv_2607_13011.eps_lt_two_mul_rho_pow_div_factorial`: non-triviality upper bound
  `ε < 2 ρ^q / q!` for any `ε`-far hypergraph (and `ε < ρ^q / q!` when `q ≥ 3` or `ρ n ∈ ℕ`).
* `Papers.arxiv_2607_13011.standardAveragingBound`: Proposition 1 (`prop1`, `main.tex:305-320`)
  both on an entire `ℓ`-uniform hypergraph and on any vertex subset `W`.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2607_13011

section HypergraphTestingDefs

variable {q : ℕ} {V : Type*}

/-- A `q`-uniform hypergraph `H` on a finite vertex set `V` has the **`ρ`-independent set
property** if `H` contains an independent set `I` of cardinality at least `ρ * |V|`. -/
def HasRhoIndepSet [Fintype V] (H : UniformHypergraph q V) (ρ : ℝ) : Prop :=
  ∃ I : Finset V, H.IsStrongIndep I ∧ ρ * (Fintype.card V : ℝ) ≤ (I.card : ℝ)

/-- Characterization of `HasRhoIndepSet`. -/
theorem hasRhoIndepSet_iff [Fintype V] {H : UniformHypergraph q V} {ρ : ℝ} :
    HasRhoIndepSet H ρ ↔
      ∃ I : Finset V, H.IsStrongIndep I ∧ ρ * (Fintype.card V : ℝ) ≤ (I.card : ℝ) :=
  Iff.rfl

/-- A `q`-uniform hypergraph `H` on `n = |V|` vertices is **`ε`-far from having a `ρ n`
independent set** if every subhypergraph `H'` obtained by removing edges from `H` that has a
`ρ`-independent set differs from `H` in at least `ε * n^q` edges. -/
def IsFarFromRhoIndep [Fintype V] (H : UniformHypergraph q V) (ρ ε : ℝ) : Prop :=
  ∀ H' : UniformHypergraph q V, H'.edges ⊆ H.edges → HasRhoIndepSet H' ρ →
    ε * (Fintype.card V : ℝ) ^ q ≤ ((H.edges.card - H'.edges.card : ℕ) : ℝ)

/-- Edge-removal characterization of `IsFarFromRhoIndep`: `H` is `ε`-far from having a
`ρ`-independent set if and only if every subset `S ⊆ V` of size at least `ρ n` induces at least
`ε n^q` edges in `H`. -/
theorem isFarFromRhoIndep_iff_forall_induce [Fintype V] [DecidableEq V]
    {H : UniformHypergraph q V} {ρ ε : ℝ} :
    IsFarFromRhoIndep H ρ ε ↔
      ∀ S : Finset V, ρ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) →
        ε * (Fintype.card V : ℝ) ^ q ≤ ((H.induce S).edges.card : ℝ) := by
  constructor
  · intro hfar S hS
    let H' : UniformHypergraph q V :=
      ⟨H.edges \ (H.induce S).edges, fun e he ↦ H.edge_card e (mem_sdiff.mp he).1⟩
    have hsub : H'.edges ⊆ H.edges := sdiff_subset
    have hind : H'.IsStrongIndep S := by
      rw [UniformHypergraph.isStrongIndep_iff]
      intro e he heS
      have h1 : e ∈ H.edges := (mem_sdiff.mp he).1
      have h2 : e ∉ (H.induce S).edges := (mem_sdiff.mp he).2
      exact h2 (UniformHypergraph.mem_induce_edges_iff.mpr ⟨h1, heS⟩)
    have hcard := hfar H' hsub ⟨S, hind, hS⟩
    have hind_sub : (H.induce S).edges ⊆ H.edges := by
      intro e he
      exact (UniformHypergraph.mem_induce_edges_iff.mp he).1
    have hdiff : H.edges.card - H'.edges.card = (H.induce S).edges.card := by
      have hs : H'.edges.card = H.edges.card - (H.induce S).edges.card :=
        card_sdiff_of_subset hind_sub
      have hle : (H.induce S).edges.card ≤ H.edges.card := card_le_card hind_sub
      omega
    simpa [hdiff] using hcard
  · intro hS H' hsub ⟨I, hI, hIcard⟩
    have hind_sub : (H.induce I).edges ⊆ H.edges \ H'.edges := by
      intro e he
      rw [UniformHypergraph.mem_induce_edges_iff] at he
      rw [mem_sdiff]
      refine ⟨he.1, fun he' ↦ ?_⟩
      exact (UniformHypergraph.isStrongIndep_iff.mp hI) e he' he.2
    have hle : ((H.induce I).edges.card : ℝ) ≤ ((H.edges.card - H'.edges.card : ℕ) : ℝ) := by
      rw [← card_sdiff_of_subset hsub]
      exact_mod_cast card_le_card hind_sub
    exact (hS I hIcard).trans hle

/-- Monotonicity of `IsFarFromRhoIndep` in the proximity parameter `ε`. -/
theorem IsFarFromRhoIndep.mono_eps [Fintype V] {H : UniformHypergraph q V} {ρ ε₁ ε₂ : ℝ}
    (h : IsFarFromRhoIndep H ρ ε₂) (hε : ε₁ ≤ ε₂) : IsFarFromRhoIndep H ρ ε₁ := by
  intro H' hsub hI
  have hpow : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ q := by positivity
  exact (mul_le_mul_of_nonneg_right hε hpow).trans (h H' hsub hI)

/-- A hypergraph satisfying `HasRhoIndepSet H ρ` is not `ε`-far when `ε > 0` and `|V| > 0`. -/
theorem not_isFarFromRhoIndep_of_hasRhoIndepSet [Fintype V] {H : UniformHypergraph q V} {ρ ε : ℝ}
    (hV : 0 < Fintype.card V) (hε : 0 < ε) (hH : HasRhoIndepSet H ρ) :
    ¬ IsFarFromRhoIndep H ρ ε := by
  intro hfar
  have h0 := hfar H Subset.rfl hH
  simp only [Nat.sub_self, Nat.cast_zero] at h0
  have hpos : (0 : ℝ) < ε * (Fintype.card V : ℝ) ^ q := by positivity
  linarith

/-- The elementary upper bound `m.choose q ≤ m^q / q!` in `ℝ`. -/
theorem choose_le_pow_div_factorial (m q : ℕ) :
    (m.choose q : ℝ) ≤ (m : ℝ) ^ q / (q.factorial : ℝ) := by
  have hnat : m.choose q * q.factorial ≤ m ^ q := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m q
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  rw [le_div_iff₀ hfac]
  exact_mod_cast hnat

/-- Strict version `m.choose q < m^q / q!` whenever `q ≥ 2` and `m ≥ 1`. -/
theorem choose_lt_pow_div_factorial {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    (m.choose q : ℝ) < (m : ℝ) ^ q / (q.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  rw [lt_div_iff₀ hfac]
  have hnat : m.choose q * q.factorial < m ^ q := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    by_cases hmq : m < q
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmq]
      exact pow_pos (by omega) q
    · have hq_le : q ≤ m := le_of_not_gt hmq
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [add_comm 2 k, Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h1 : m.descFactorial k ≤ m ^ k := Nat.descFactorial_le_pow m k
      have h2 : m - (k + 1) < m := by omega
      have h3 : m - k ≤ m := Nat.sub_le m k
      have hprod1 : (m - k) * m.descFactorial k ≤ m ^ k * m := by
        rw [mul_comm (m ^ k) m]
        exact Nat.mul_le_mul h3 h1
      have hpos : 0 < m ^ k * m := by positivity
      calc
        (m - (k + 1)) * ((m - k) * m.descFactorial k)
            ≤ (m - (k + 1)) * (m ^ k * m) := Nat.mul_le_mul_left _ hprod1
        _ < m * (m ^ k * m) := Nat.mul_lt_mul_of_pos_right h2 hpos
        _ = m ^ k * m * m := by ring
  exact_mod_cast hnat

/-- Strict binomial bound `⌈x⌉₊.choose q < x^q / q!` for `q ≥ 3` and `x > 0`. -/
theorem choose_ceil_lt_pow_div_factorial {x : ℝ} {q : ℕ} (hx : 0 < x) (hq : 3 ≤ q) :
    ((⌈x⌉₊).choose q : ℝ) < x ^ q / (q.factorial : ℝ) := by
  set m := ⌈x⌉₊
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  rw [lt_div_iff₀ hfac]
  have hcast : ((m.choose q * q.factorial : ℕ) : ℝ) = (m.descFactorial q : ℝ) := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  rw [← Nat.cast_mul, hcast]
  by_cases hmq : m < q
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmq, Nat.cast_zero]
    positivity
  · have hq_le : q ≤ m := le_of_not_gt hmq
    have hm_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
    have hx_le : x ≤ (m : ℝ) := Nat.le_ceil x
    have hm1_lt : ((m - 1 : ℕ) : ℝ) < x := by
      have hm_pos : 1 ≤ m := by omega
      rw [Nat.cast_sub hm_pos, Nat.cast_one]
      linarith
    have hm2_lt : ((m - 2 : ℕ) : ℝ) < x - 1 := by
      have hm2 : 2 ≤ m := by omega
      rw [Nat.cast_sub hm2]
      norm_num
      linarith
    have hx_gt1 : 1 < x := by
      have : (2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
        have : 2 ≤ m - 1 := by omega
        exact_mod_cast this
      linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
    have hdesc : ∀ r : ℕ, r ≤ m → (m.descFactorial r : ℝ) =
        ∏ i ∈ Finset.range r, ((m - i : ℕ) : ℝ) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih (by omega), mul_comm]
    rw [hdesc (3 + k) hq_le]
    have hsplit : ∏ i ∈ Finset.range (3 + k), ((m - i : ℕ) : ℝ) =
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) *
          ∏ j ∈ Finset.range k, ((m - (3 + j) : ℕ) : ℝ) := by
      rw [Finset.prod_range_add, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one]
      simp [mul_assoc]
    rw [hsplit, pow_add]
    have hfirst : (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) < x ^ 3 := by
      have h1 : (m : ℝ) * ((m - 2 : ℕ) : ℝ) < (x + 1) * (x - 1) := by
        nlinarith [show (0 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) by positivity]
      have h2 : (x + 1) * (x - 1) < x ^ 2 := by nlinarith
      have h3 : (m : ℝ) * ((m - 2 : ℕ) : ℝ) < x ^ 2 := h1.trans h2
      have h4 : (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) =
          ((m : ℝ) * ((m - 2 : ℕ) : ℝ)) * ((m - 1 : ℕ) : ℝ) := by ring
      rw [h4]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) * ((m - 2 : ℕ) : ℝ) := by positivity
      have hm10 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
      calc
        ((m : ℝ) * ((m - 2 : ℕ) : ℝ)) * ((m - 1 : ℕ) : ℝ)
            ≤ x ^ 2 * ((m - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h3.le hm10
        _ < x ^ 2 * x := mul_lt_mul_of_pos_left hm1_lt (by positivity)
        _ = x ^ 3 := by ring
    have hrest : ∏ j ∈ Finset.range k, ((m - (3 + j) : ℕ) : ℝ) ≤ x ^ k := by
      have hterm : ∀ j ∈ Finset.range k, ((m - (3 + j) : ℕ) : ℝ) ≤ x := by
        intro j _
        have hle : m - (3 + j) ≤ m - 1 := by omega
        exact (Nat.cast_le.mpr hle).trans hm1_lt.le
      calc
        ∏ j ∈ Finset.range k, ((m - (3 + j) : ℕ) : ℝ)
            ≤ ∏ _j ∈ Finset.range k, x :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
        _ = x ^ k := by simp
    have hrest0 : (0 : ℝ) ≤ ∏ j ∈ Finset.range k, ((m - (3 + j) : ℕ) : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    calc
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) *
          ∏ j ∈ Finset.range k, ((m - (3 + j) : ℕ) : ℝ)
          ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * x ^ k :=
        mul_le_mul_of_nonneg_left hrest (by positivity)
      _ < x ^ 3 * x ^ k := mul_lt_mul_of_pos_right hfirst (by positivity)

/-- For any `q ≥ 2`, `0 < ρ < 1`, and `|V| ≥ 1`, any `ε`-far hypergraph satisfies the
non-triviality bound `ε < 2 ρ^q / q!` (and `ε < ρ^q / q!` whenever `q ≥ 3` or `ρ n ∈ ℕ`). -/
theorem eps_lt_two_mul_rho_pow_div_factorial [Fintype V]
    {H : UniformHypergraph q V} {ρ ε : ℝ} (hq : 2 ≤ q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hV : 0 < Fintype.card V) (hfar : IsFarFromRhoIndep H ρ ε) :
    ε < 2 * ρ ^ q / (q.factorial : ℝ) := by
  classical
  set n := Fintype.card V
  set m := ⌈ρ * (n : ℝ)⌉₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
  have hρn_lt : ρ * (n : ℝ) < (n : ℝ) := by nlinarith
  have hm_le_n : m ≤ n := Nat.ceil_le.mpr hρn_lt.le
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa [n] using hm_le_n)
  have hSge : ρ * (n : ℝ) ≤ (S.card : ℝ) := by
    rw [hScard]
    exact Nat.le_ceil _
  have hedge : ε * (n : ℝ) ^ q ≤ ((H.induce S).edges.card : ℝ) :=
    (isFarFromRhoIndep_iff_forall_induce.mp hfar) S hSge
  have hchoose : ((H.induce S).edges.card : ℝ) ≤ (m.choose q : ℝ) := by
    have h1 : (H.induce S).edges.card ≤ S.card.choose q := by
      simpa [UniformHypergraph.edges_induce] using H.card_filter_edges_le S
    rw [hScard] at h1
    exact_mod_cast h1
  have hbound : (m.choose q : ℝ) < 2 * (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) := by
    by_cases hq3 : 3 ≤ q
    · have hlt : (m.choose q : ℝ) < (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) :=
        choose_ceil_lt_pow_div_factorial hρn_pos hq3
      have hpos : (0 : ℝ) < (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) := by positivity
      have h2 : 2 * (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) =
          2 * ((ρ * (n : ℝ)) ^ q / (q.factorial : ℝ)) := by ring
      linarith
    · have hq2 : q = 2 := by omega
      subst hq2
      by_cases hm2 : m < 2
      · rw [Nat.choose_eq_zero_of_lt hm2, Nat.cast_zero]
        positivity
      · have hm_ge2 : 2 ≤ m := le_of_not_gt hm2
        have hρn_gt1 : 1 < ρ * (n : ℝ) := by
          have : (m : ℝ) < ρ * (n : ℝ) + 1 := Nat.ceil_lt_add_one hρn_pos.le
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
          linarith
        have hm_lt : (m : ℝ) < ρ * (n : ℝ) + 1 := Nat.ceil_lt_add_one hρn_pos.le
        have hm1_lt : ((m - 1 : ℕ) : ℝ) < ρ * (n : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        have hch2 : (m.choose 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 := by
          have := Nat.choose_two_right m
          have h2 : 2 * m.choose 2 = m * (m - 1) := by
            rw [this]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
          have h2r : (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
            exact_mod_cast h2
          linarith
        rw [hch2]
        simp only [Nat.factorial_two, Nat.cast_ofNat]
        nlinarith [show (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) by positivity]
  have hfinal : ε * (n : ℝ) ^ q < (2 * ρ ^ q / (q.factorial : ℝ)) * (n : ℝ) ^ q := by
    have hrhs : 2 * (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) =
        (2 * ρ ^ q / (q.factorial : ℝ)) * (n : ℝ) ^ q := by
      rw [mul_pow]; ring
    linarith
  exact lt_of_mul_lt_mul_right hfinal (by positivity)

/-- Tighter non-triviality bound `ε < ρ^q / q!` when `ρ * n` is an exact natural number. -/
theorem eps_lt_rho_pow_div_factorial_of_nat_mul [Fintype V]
    {H : UniformHypergraph q V} {ρ ε : ℝ} {m : ℕ} (hq : 2 ≤ q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hV : 0 < Fintype.card V) (hm : (m : ℝ) = ρ * (Fintype.card V : ℝ))
    (hfar : IsFarFromRhoIndep H ρ ε) :
    ε < ρ ^ q / (q.factorial : ℝ) := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero] at hm
    have : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
    linarith
  have hm_le_n : m ≤ n := by
    have : (m : ℝ) < (n : ℝ) := by rw [hm]; nlinarith
    exact_mod_cast this.le
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa [n] using hm_le_n)
  have hSge : ρ * (n : ℝ) ≤ (S.card : ℝ) := by rw [hScard, hm]
  have hedge : ε * (n : ℝ) ^ q ≤ ((H.induce S).edges.card : ℝ) :=
    (isFarFromRhoIndep_iff_forall_induce.mp hfar) S hSge
  have hchoose : ((H.induce S).edges.card : ℝ) ≤ (m.choose q : ℝ) := by
    have h1 : (H.induce S).edges.card ≤ S.card.choose q := by
      simpa [UniformHypergraph.edges_induce] using H.card_filter_edges_le S
    rw [hScard] at h1
    exact_mod_cast h1
  have hlt : (m.choose q : ℝ) < (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) := by
    rw [← hm]
    exact choose_lt_pow_div_factorial hm_pos hq
  have hfinal : ε * (n : ℝ) ^ q < (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) :=
    (hedge.trans hchoose).trans_lt hlt
  rw [mul_pow, mul_div_right_comm] at hfinal
  exact lt_of_mul_lt_mul_right hfinal (by positivity)

/-! ### Sampling-Based Property Testing Model -/

/-- Acceptance probability of a deterministic predicate `accept` evaluated on the induced
subhypergraph `H[S]` of a uniformly chosen `s`-element vertex subset `S ⊆ V` (without
replacement). -/
noncomputable def sampleAcceptProb [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) (s : ℕ)
    (accept : Finset V → UniformHypergraph q V → Prop) : ℝ :=
  let _ := Classical.decPred (fun S : Finset V ↦ accept S (H.induce S))
  (((Finset.univ.powersetCard s).filter fun S ↦ accept S (H.induce S)).card : ℝ) /
    ((Fintype.card V).choose s : ℝ)

/-- Explicit cardinality formula for `sampleAcceptProb`. -/
theorem sampleAcceptProb_eq_card_div [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) (s : ℕ)
    (accept : Finset V → UniformHypergraph q V → Prop)
    [DecidablePred fun S : Finset V ↦ accept S (H.induce S)] :
    sampleAcceptProb H s accept =
      (((Finset.univ.powersetCard s).filter fun S ↦ accept S (H.induce S)).card : ℝ) /
        ((Fintype.card V).choose s : ℝ) := by
  simp only [sampleAcceptProb]
  congr 3
  ext S
  simp

/-- Measure-theoretic identity: `sampleAcceptProb` equals the `uniformOn` probability over
`univ.powersetCard s`. -/
theorem sampleAcceptProb_eq_uniformOn_real [Fintype V] [DecidableEq V]
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    (H : UniformHypergraph q V) (s : ℕ)
    (accept : Finset V → UniformHypergraph q V → Prop) :
    sampleAcceptProb H s accept =
      (uniformOn (((Finset.univ : Finset V).powersetCard s : Finset (Finset V)) :
          Set (Finset V))).real
        {S : Finset V | accept S (H.induce S)} := by
  classical
  set Ω : Finset (Finset V) := (Finset.univ : Finset V).powersetCard s
  rw [sampleAcceptProb]
  have hinter : (Ω : Set (Finset V)) ∩ {S : Finset V | accept S (H.induce S)} =
      ((Ω.filter fun S ↦ accept S (H.induce S)) : Set (Finset V)) := by
    ext S
    simp [Ω]
  rw [measureReal_def, ← uniformOn_inter_self Ω.finite_toSet, hinter, uniformOn_apply_finset,
    inter_eq_right.mpr (filter_subset _ _), ENNReal.toReal_div]
  simp [Ω, Finset.card_powersetCard]

/-- Monotonicity of `sampleAcceptProb` in the acceptance predicate. -/
theorem sampleAcceptProb_mono [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) (s : ℕ)
    {p₁ p₂ : Finset V → UniformHypergraph q V → Prop}
    (h : ∀ S ∈ Finset.univ.powersetCard s, p₁ S (H.induce S) → p₂ S (H.induce S)) :
    sampleAcceptProb H s p₁ ≤ sampleAcceptProb H s p₂ := by
  classical
  simp only [sampleAcceptProb]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun S hS ↦ ?_))
    (by positivity)
  rw [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, h S hS.1 hS.2⟩

/-- A sample-based `ε`-tester for the `ρ`-independent set property with sample complexity `s` and
completeness / soundness thresholds `δ > γ > 0` (`main.tex:139-140`). It inspects only the
induced subhypergraph `H[S]` on a uniform random `s`-element subset `S ⊆ V`. -/
structure IsRhoIndepTester (q : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (ρ ε δ γ : ℝ) (s : ℕ) (accept : Finset V → UniformHypergraph q V → Prop) : Prop where
  /-- The sample size does not exceed the number of vertices. -/
  sample_le_card : s ≤ Fintype.card V
  /-- Soundness threshold is strictly positive. -/
  gamma_pos : 0 < γ
  /-- Completeness strictly exceeds soundness (`δ > γ`). -/
  gamma_lt_delta : γ < δ
  /-- Completeness: hypergraphs with a `ρ n`-independent set are accepted with probability `≥ δ`. -/
  completeness : ∀ H : UniformHypergraph q V, HasRhoIndepSet H ρ →
    δ ≤ sampleAcceptProb H s accept
  /-- Soundness: `ε`-far hypergraphs are accepted with probability `≤ γ`. -/
  soundness : ∀ H : UniformHypergraph q V, IsFarFromRhoIndep H ρ ε →
    sampleAcceptProb H s accept ≤ γ

/-- The natural sample-based tester predicate (used in the proof of Theorem 1, `main.tex:514`):
accepts a sample `S` if and only if `H[S]` contains an independent set of size at least
`⌊ρ * |S|⌋₊` (or `⌈ρ * |S|⌉₊` when `S = univ`, matching exact `HasRhoIndepSet` on full
inspection). -/
def naturalIndepAccept [Fintype V] (ρ : ℝ) (S : Finset V) (HS : UniformHypergraph q V) : Prop :=
  if S.card = Fintype.card V then
    HasRhoIndepSet HS ρ
  else
    ∃ I : Finset V, I ⊆ S ∧ HS.IsStrongIndep I ∧ ⌊ρ * (S.card : ℝ)⌋₊ ≤ I.card

/-- When `s < |V|`, the natural tester checks whether `H[S]` has an independent set of size at
least `⌊ρ * s⌋₊`. -/
theorem naturalIndepAccept_of_lt [Fintype V] {ρ : ℝ} {S : Finset V}
    (hS : S.card < Fintype.card V) {HS : UniformHypergraph q V} :
    naturalIndepAccept ρ S HS ↔
      ∃ I : Finset V, I ⊆ S ∧ HS.IsStrongIndep I ∧ ⌊ρ * (S.card : ℝ)⌋₊ ≤ I.card := by
  simp [naturalIndepAccept, Nat.ne_of_lt hS]

/-- When `S = univ`, the natural tester checks `HasRhoIndepSet HS ρ` exactly. -/
theorem naturalIndepAccept_univ [Fintype V] {ρ : ℝ} {HS : UniformHypergraph q V} :
    naturalIndepAccept ρ Finset.univ HS ↔ HasRhoIndepSet HS ρ := by
  simp [naturalIndepAccept]

end HypergraphTestingDefs

/-! ### Proposition 1: Standard Averaging Bound (`prop1`, `main.tex:305-320`) -/

section StandardAveragingBound

variable {ℓ : ℕ} {V : Type*}

/-- Degree of a vertex `v` in the subhypergraph of `H` induced on `W` is at most
`(#W - 1).choose (ℓ - 1)` when `v ∈ W`. -/
theorem degree_induce_le_choose [DecidableEq V] (H : UniformHypergraph ℓ V)
    (W : Finset V) {v : V} (hv : v ∈ W) :
    (H.induce W).degree v ≤ (W.card - 1).choose (ℓ - 1) := by
  rw [UniformHypergraph.degree_def]
  have hmap : ((H.induce W).incEdges v).card =
      (((H.induce W).incEdges v).image (·.erase v)).card := by
    symm
    apply card_image_of_injOn
    intro e₁ he₁ e₂ he₂ heq
    have hv1 : v ∈ e₁ := (UniformHypergraph.mem_incEdges_iff.mp he₁).2
    have hv2 : v ∈ e₂ := (UniformHypergraph.mem_incEdges_iff.mp he₂).2
    dsimp only at heq
    rw [← insert_erase hv1, ← insert_erase hv2, heq]
  rw [hmap]
  have hsub : ((H.induce W).incEdges v).image (·.erase v) ⊆ (W.erase v).powersetCard (ℓ - 1) := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    obtain ⟨heE, hve⟩ := UniformHypergraph.mem_incEdges_iff.mp he
    obtain ⟨heH, heW⟩ := UniformHypergraph.mem_induce_edges_iff.mp heE
    rw [mem_powersetCard]
    refine ⟨erase_subset_erase v heW, ?_⟩
    rw [card_erase_of_mem hve, H.edge_card e heH]
  calc
    (((H.induce W).incEdges v).image (·.erase v)).card
        ≤ ((W.erase v).powersetCard (ℓ - 1)).card := card_le_card hsub
    _ = (W.erase v).card.choose (ℓ - 1) := card_powersetCard _ _
    _ = (W.card - 1).choose (ℓ - 1) := by rw [card_erase_of_mem hv]

/-- Handshaking lemma on an induced subhypergraph `H[W]`: the sum of degrees of vertices in `W`
equals `ℓ * #(H.induce W).edges`. -/
theorem sum_degree_induce_eq_mul_card_edges [DecidableEq V]
    (H : UniformHypergraph ℓ V) (W : Finset V) :
    ∑ v ∈ W, (H.induce W).degree v = ℓ * (H.induce W).edges.card := by
  have hdeg : ∀ v ∈ W, (H.induce W).degree v =
      ∑ e ∈ (H.induce W).edges, if v ∈ e then 1 else 0 := by
    intro v _
    rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, card_filter]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_comm]
  have hedge : ∀ e ∈ (H.induce W).edges, (∑ v ∈ W, if v ∈ e then 1 else 0) = ℓ := by
    intro e he
    obtain ⟨heH, heW⟩ := UniformHypergraph.mem_induce_edges_iff.mp he
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr heW, H.edge_card e heH]
  rw [Finset.sum_congr rfl hedge, sum_const, smul_eq_mul, mul_comm]

/-- **Proposition 1 (Standard Averaging Bound — multiplicative form on a subset `W`)**
(`main.tex:305-320`): for an `ℓ`-uniform hypergraph `H`, any vertex subset `W`, and any
real threshold `d`, the set `S = {v ∈ W | d < deg_{H[W]}(v)}` satisfies
`|S| * (choose(|W| - 1, ℓ - 1) - d) ≥ ℓ |E(H[W])| - d |W|`. -/
theorem standardAveragingBound_mul_on [DecidableEq V] (H : UniformHypergraph ℓ V)
    (W : Finset V) (d : ℝ) :
    ((W.filter fun v ↦ d < ((H.induce W).degree v : ℝ)).card : ℝ) *
        ((((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) - d) ≥
      (ℓ : ℝ) * ((H.induce W).edges.card : ℝ) - d * (W.card : ℝ) := by
  set S := W.filter fun v ↦ d < ((H.induce W).degree v : ℝ)
  set T := W.filter fun v ↦ ¬ (d < ((H.induce W).degree v : ℝ))
  have hsum_nat := sum_degree_induce_eq_mul_card_edges H W
  have hsum : ∑ v ∈ W, ((H.induce W).degree v : ℝ) =
      (ℓ : ℝ) * ((H.induce W).edges.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hsplit : ∑ v ∈ W, ((H.induce W).degree v : ℝ) =
      (∑ v ∈ S, ((H.induce W).degree v : ℝ)) + ∑ v ∈ T, ((H.induce W).degree v : ℝ) :=
    (sum_filter_add_sum_filter_not W (fun v ↦ d < ((H.induce W).degree v : ℝ)) _).symm
  have hS : ∑ v ∈ S, ((H.induce W).degree v : ℝ) ≤
      (S.card : ℝ) * (((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) := by
    calc
      ∑ v ∈ S, ((H.induce W).degree v : ℝ)
          ≤ ∑ _v ∈ S, (((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) := by
        refine sum_le_sum fun v hv ↦ ?_
        exact_mod_cast degree_induce_le_choose H W (mem_filter.mp hv).1
      _ = (S.card : ℝ) * (((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
  have hT : ∑ v ∈ T, ((H.induce W).degree v : ℝ) ≤ (T.card : ℝ) * d := by
    calc
      ∑ v ∈ T, ((H.induce W).degree v : ℝ) ≤ ∑ _v ∈ T, d := by
        refine sum_le_sum fun v hv ↦ ?_
        exact le_of_not_gt (mem_filter.mp hv).2
      _ = (T.card : ℝ) * d := by rw [sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) + (T.card : ℝ) = (W.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := W)
      (p := fun v ↦ d < ((H.induce W).degree v : ℝ))
  have hmul_d : (S.card : ℝ) * d + (T.card : ℝ) * d = d * (W.card : ℝ) := by
    linear_combination d * hcard
  have hLHS : (S.card : ℝ) * ((((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) - d) =
      (S.card : ℝ) * (((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) - (S.card : ℝ) * d := by ring
  linarith

/-- **Proposition 1 (Standard Averaging Bound on a vertex subset `W`)** (`prop1`,
`main.tex:305-320`): in an `ℓ`-uniform hypergraph `H[W]`, whenever
`0 < d < choose(|W| - 1, ℓ - 1)` and `d |W| < ℓ |E(H[W])|`, the number of vertices in `W` with
degree exceeding `d` is at least
`(ℓ |E(H[W])| - d |W|) / (choose(|W| - 1, ℓ - 1) - d)`, which strictly exceeds
`(ℓ |E(H[W])| - d |W|) / choose(|W| - 1, ℓ - 1)`. -/
theorem standardAveragingBound_on [DecidableEq V] (H : UniformHypergraph ℓ V)
    (W : Finset V) {d : ℝ} (hd0 : 0 < d)
    (hdlt : d < (((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ))
    (hnum : d * (W.card : ℝ) < (ℓ : ℝ) * ((H.induce W).edges.card : ℝ)) :
    ((ℓ : ℝ) * ((H.induce W).edges.card : ℝ) - d * (W.card : ℝ)) /
        ((((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) - d) ≤
        ((W.filter fun v ↦ d < ((H.induce W).degree v : ℝ)).card : ℝ) ∧
      ((ℓ : ℝ) * ((H.induce W).edges.card : ℝ) - d * (W.card : ℝ)) /
          (((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) <
        ((ℓ : ℝ) * ((H.induce W).edges.card : ℝ) - d * (W.card : ℝ)) /
          ((((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) - d) := by
  have hmul := standardAveragingBound_mul_on H W d
  have hden : 0 < (((W.card - 1).choose (ℓ - 1) : ℕ) : ℝ) - d := sub_pos.mpr hdlt
  have hnum_pos : 0 < (ℓ : ℝ) * ((H.induce W).edges.card : ℝ) - d * (W.card : ℝ) :=
    sub_pos.mpr hnum
  refine ⟨(div_le_iff₀ hden).mpr hmul, ?_⟩
  exact div_lt_div_of_pos_left hnum_pos hden (sub_lt_self _ hd0)

/-- **Proposition 1 (Standard Averaging Bound on `H`)** (`prop1`, `main.tex:305-320`): full-vertex
version on `H : UniformHypergraph ℓ V`. -/
theorem standardAveragingBound [Fintype V] [DecidableEq V] (H : UniformHypergraph ℓ V)
    {d : ℝ} (hd0 : 0 < d)
    (hdlt : d < (((Fintype.card V - 1).choose (ℓ - 1) : ℕ) : ℝ))
    (hnum : d * (Fintype.card V : ℝ) < (ℓ : ℝ) * (H.edges.card : ℝ)) :
    ((ℓ : ℝ) * (H.edges.card : ℝ) - d * (Fintype.card V : ℝ)) /
        ((((Fintype.card V - 1).choose (ℓ - 1) : ℕ) : ℝ) - d) ≤
        ((Finset.univ.filter fun v : V ↦ d < (H.degree v : ℝ)).card : ℝ) ∧
      ((ℓ : ℝ) * (H.edges.card : ℝ) - d * (Fintype.card V : ℝ)) /
          (((Fintype.card V - 1).choose (ℓ - 1) : ℕ) : ℝ) <
        ((ℓ : ℝ) * (H.edges.card : ℝ) - d * (Fintype.card V : ℝ)) /
          ((((Fintype.card V - 1).choose (ℓ - 1) : ℕ) : ℝ) - d) := by
  have h := standardAveragingBound_on H Finset.univ hd0 (by simpa using hdlt)
    (by simpa [UniformHypergraph.induce_univ] using hnum)
  simpa [UniformHypergraph.induce_univ] using h

end StandardAveragingBound

end Papers.arxiv_2607_13011
