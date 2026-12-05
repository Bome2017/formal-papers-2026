module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roy Hermann,
"Reflection of optimal supports for k-wise independent bits",
arXiv:2609.25595 (v1), https://arxiv.org/abs/2609.25595v1.
Original paper copyright (c) 2026 Roy Hermann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Paired Bases, Basic Moment Solutions, and Node Reflection

This module formalizes the foundational objects and algebraic identities for the count-distribution
linear program associated with $k$-wise independent Bernoulli variables on $\{0, \dots, n\}$:

1. **Falling-binomial polynomial basis**: `Papers.arxiv_2609_25595.binomPoly` defines the degree-$r$
   polynomial $\binom{X}{r} = \frac{1}{r!} X(X - 1)\cdots(X - r + 1)$ over `ℝ`, proves that it
   evaluates to $\binom{s}{r}$ on natural numbers, establishes that $\{\binom{X}{r}\}_{0 \le r < m}$
   is a linear basis of `Polynomial.degreeLT ℝ m`, and proves the exact binomial moment identity
   $\sum_{x=0}^n \binom{n}{x} p^x (1 - p)^{n - x} \binom{x}{r} = \binom{n}{r} p^r$
   for all $p \in \mathbb{R}$.
2. **Unique signed basic weight solutions**: `Papers.arxiv_2609_25595.IsSignedMomentSolution` and
   `basicWeight` construct the unique signed weight vector $w^I(p)$ supported on
   any finite node set $I \subseteq \mathbb{N}$ matching the falling-binomial moments of orders
   $r < |I|$, prove exact agreement with the $\mathrm{Bin}(n, p)$ law on all polynomials of degree
   strictly less than $|I|$, and derive the Lagrange-basis expectation representation
   $w_s^I(p) = \sum_{x=0}^n \binom{n}{x} p^x (1 - p)^{n - x} L_s^I(x)$.
3. **Feasibility predicates and parameter sets**: `Papers.arxiv_2609_25595.IsFeasibleAt`,
   `interiorFeasibleSet`, and `fullFeasibleSet` capture
   nonnegativity of all basic weights at a parameter $p$, on $(0, 1)$, and on $[0, 1]$.
4. **Even-$k$ paired bases and reflection involution**: `Papers.arxiv_2609_25595.IsPairedBasis`,
   `reflectNodes`, and `reflectBasis` formalize the paired
   dual-feasible support family $I = J \cup \{n\}$ with $J = \bigcup_{j=1}^{k/2} \{a_j, a_j + 1\}$
   and $a_{j+1} \ge a_j + 2$, together with the node reflection $s \mapsto n - 1 - s$ fixing $n$,
   its involutive and cardinality-preserving properties, and preservation of paired bases.

## Main declarations

* `Papers.arxiv_2609_25595.binomPoly`, `Papers.arxiv_2609_25595.eval_binomPoly_nat`,
  `linearIndependent_binomPoly`, `span_binomPoly_eq_degreeLT`,
  `Papers.arxiv_2609_25595.sum_choose_pow_mul_choose`
* `IsSignedMomentSolution`, `existsUnique_signedMomentSolution`,
  `Papers.arxiv_2609_25595.basicWeight`, `Papers.arxiv_2609_25595.sum_basicWeight_choose_eq`,
  `sum_basicWeight_eq_one`, `eq_basicWeight_of_moment_range`,
  `Papers.arxiv_2609_25595.sum_range_basicWeight_choose_eq`,
  `Papers.arxiv_2609_25595.sum_basicWeight_eval_eq_sum_binom`,
  `Papers.arxiv_2609_25595.sum_basicWeight_eval_eq_sum_binom_of_natDegree_lt`,
  `Papers.arxiv_2609_25595.basicWeight_eq_sum_binom_lagrange`
* `Papers.arxiv_2609_25595.IsFeasibleAt`, `Papers.arxiv_2609_25595.interiorFeasibleSet`,
  `Papers.arxiv_2609_25595.fullFeasibleSet`
* `Papers.arxiv_2609_25595.IsPairedBasis`, `Papers.arxiv_2609_25595.forall_lt_add_two_le_iff`,
  `Papers.arxiv_2609_25595.exists_isPairedBasis`, `Papers.arxiv_2609_25595.finite_isPairedBasis`,
  `Papers.arxiv_2609_25595.reflectNodes`, `Papers.arxiv_2609_25595.reflectBasis`,
  `Papers.arxiv_2609_25595.reflectNodes_pair`, `Papers.arxiv_2609_25595.reflectNodes_reflectNodes`,
  `reflectBasis_reflectBasis`, `card_sdiff_reflectBasis`,
  `Papers.arxiv_2609_25595.IsPairedBasis.reflectBasis`

## Source correspondence

* Section 1 (`reflection-note.tex`, lines 32–36, `\label{eq:moments}`): moment equations and
  binomial falling-factorial moments in `Papers.arxiv_2609_25595.sum_choose_pow_mul_choose`,
  `Papers.arxiv_2609_25595.IsSignedMomentSolution`, and
  `Papers.arxiv_2609_25595.sum_range_basicWeight_choose_eq`.
* Section 1 (`reflection-note.tex`, lines 40–47, `\label{eq:basis}`): even-$k$ paired bases,
  falling-binomial basis of `Polynomial.degreeLT`, unique basic weights $w_s^I(p)$, and feasibility
  in `Papers.arxiv_2609_25595.binomPoly`, `Papers.arxiv_2609_25595.span_binomPoly_eq_degreeLT`,
  `existsUnique_signedMomentSolution`, `basicWeight`,
  `Papers.arxiv_2609_25595.IsFeasibleAt`, `Papers.arxiv_2609_25595.IsPairedBasis`, and
  `Papers.arxiv_2609_25595.forall_lt_add_two_le_iff`.
* Section 1 (`reflection-note.tex`, lines 48–53, `\label{eq:star}`): the involution $J^*$ and $I^*$,
  pair reflection $\{a, a + 1\} \mapsto \{n - a - 2, n - a - 1\}$, and preservation of paired bases
  in `Papers.arxiv_2609_25595.reflectNodes`, `Papers.arxiv_2609_25595.reflectBasis`,
  `reflectNodes_pair`, `reflectBasis_reflectBasis`, and
  `Papers.arxiv_2609_25595.IsPairedBasis.reflectBasis`.
* Section 2 (`reflection-note.tex`, lines 64–66 and 79–82, `\Fint(I)` and `\label{eq:expectation}`):
  `interiorFeasibleSet`, `sum_basicWeight_eval_eq_sum_binom`,
  and `basicWeight_eq_sum_binom_lagrange`; endpoint feasibility set in Section 3
  (`reflection-note.tex`, lines 146–148) via `fullFeasibleSet`, and transition
  multiplicity symmetry (`reflection-note.tex`, lines 137–141) via
  `Papers.arxiv_2609_25595.card_sdiff_reflectBasis`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2609_25595

/-! ### Falling-binomial polynomial basis -/

/-- The degree-$r$ falling-binomial polynomial
$\binom{X}{r} = (r!)^{-1} X(X - 1)\cdots(X - r + 1)$ over `ℝ`. -/
noncomputable def binomPoly (r : ℕ) : ℝ[X] :=
  Polynomial.C (r.factorial : ℝ)⁻¹ * descPochhammer ℝ r

/-- Explicit formula for `binomPoly` in terms of `descPochhammer`. -/
theorem binomPoly_def (r : ℕ) :
    binomPoly r = Polynomial.C (r.factorial : ℝ)⁻¹ * descPochhammer ℝ r := by
  rfl

/-- At order `0`, the falling-binomial polynomial is the constant polynomial `1`. -/
@[simp]
theorem binomPoly_zero : binomPoly 0 = 1 := by
  simp [binomPoly]

/-- Every falling-binomial polynomial `binomPoly r` over `ℝ` is nonzero. -/
theorem binomPoly_ne_zero (r : ℕ) : binomPoly r ≠ 0 := by
  rw [binomPoly_def]
  have hfac : (r.factorial : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hfac) (monic_descPochhammer ℝ r).ne_zero

@[simp]
theorem natDegree_binomPoly (r : ℕ) : (binomPoly r).natDegree = r := by
  rw [binomPoly_def]
  have hfac : (r.factorial : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  rw [Polynomial.natDegree_C_mul hfac, descPochhammer_natDegree]

/-- The degree of `binomPoly r` in `WithBot ℕ` is `r`. -/
theorem degree_binomPoly (r : ℕ) : (binomPoly r).degree = r := by
  rw [Polynomial.degree_eq_natDegree (binomPoly_ne_zero r), natDegree_binomPoly]

@[simp]
theorem eval_binomPoly_nat (r s : ℕ) : (binomPoly r).eval (s : ℝ) = (s.choose r : ℝ) := by
  rw [binomPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), one_mul]

private lemma coeff_top_binomPoly_ne_zero (r : ℕ) : (binomPoly r).coeff r ≠ 0 := by
  nth_rw 2 [← natDegree_binomPoly r]
  rw [Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (binomPoly_ne_zero r)

private lemma linearIndependent_binomPoly_nat :
    LinearIndependent ℝ (fun r : ℕ ↦ binomPoly r) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  let t : Finset ℕ := s.filter fun r ↦ g r ≠ 0
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  let r₀ := t.max' ht
  have hr₀_mem : r₀ ∈ t := Finset.max'_mem t ht
  have hgr₀ : g r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have htsum : ∑ r ∈ t, g r • binomPoly r = ∑ r ∈ s, g r • binomPoly r := by
    refine Finset.sum_subset (Finset.filter_subset _ s) fun r hrs hrt ↦ ?_
    have hgr0 : g r = 0 := by
      by_contra hne
      exact hrt (Finset.mem_filter.mpr ⟨hrs, hne⟩)
    rw [hgr0, zero_smul]
  have hsum : (∑ r ∈ t, g r • binomPoly r).coeff r₀ = 0 := by
    rw [htsum, hg, Polynomial.coeff_zero]
  rw [Polynomial.finsetSum_coeff, ← Finset.add_sum_erase _ _ hr₀_mem] at hsum
  have herase : ∑ r ∈ t.erase r₀, (g r • binomPoly r).coeff r₀ = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rcases Finset.mem_erase.mp hr with ⟨hne_r, hr_mem⟩
    have hlt : r < r₀ := lt_of_le_of_ne (Finset.le_max' t r hr_mem) hne_r
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_binomPoly r).trans_lt hlt), mul_zero]
  rw [herase, add_zero, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hsum
  exact mul_ne_zero hgr₀ (coeff_top_binomPoly_ne_zero r₀) hsum

/-- For every `m : ℕ`, the first `m` falling-binomial polynomials
`binomPoly 0, …, binomPoly (m - 1)` are linearly independent over `ℝ`. -/
theorem linearIndependent_binomPoly (m : ℕ) :
    LinearIndependent ℝ (fun r : Fin m ↦ binomPoly r) :=
  linearIndependent_binomPoly_nat.comp (fun r : Fin m ↦ (r : ℕ)) Fin.val_injective

/-- For every `m : ℕ`, the real linear span of `{binomPoly r | r < m}` equals the space
`Polynomial.degreeLT ℝ m` of polynomials of degree strictly less than `m`. -/
theorem span_binomPoly_eq_degreeLT (m : ℕ) :
    Submodule.span ℝ (Set.range fun r : Fin m ↦ binomPoly r) = Polynomial.degreeLT ℝ m := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro P ⟨r, rfl⟩
    rw [SetLike.mem_coe, Polynomial.mem_degreeLT, degree_binomPoly]
    exact Nat.cast_lt.mpr r.isLt
  · induction m with
    | zero =>
      intro P hP
      rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hP
      have hP0 : P = 0 := Polynomial.degree_eq_bot.mp (by
        rcases eq_bot_or_bot_lt P.degree with hbot | hpos
        · exact hbot
        · lift P.degree to ℕ using hpos.ne' with d hd
          exact absurd hP (not_lt_of_ge (Nat.cast_nonneg d)))
      rw [hP0]
      exact Submodule.zero_mem _
    | succ m ih =>
      intro P hP
      rw [Polynomial.mem_degreeLT] at hP
      let c : ℝ := P.coeff m / (binomPoly m).coeff m
      let Q : ℝ[X] := P - c • binomPoly m
      have hQ_coeff : ∀ k ≥ m, Q.coeff k = 0 := by
        intro k hk
        rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hk with rfl | hgt
        · dsimp only [c]
          rw [div_mul_cancel₀ _ (coeff_top_binomPoly_ne_zero m), sub_self]
        · have hPk : P.coeff k = 0 := by
            rcases eq_or_ne P 0 with rfl | hPne
            · simp
            · apply Polynomial.coeff_eq_zero_of_natDegree_lt
              rw [Polynomial.degree_eq_natDegree hPne, Nat.cast_lt] at hP
              omega
          have hbk : (binomPoly m).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_binomPoly m).trans_lt hgt)
          rw [hPk, hbk, mul_zero, sub_zero]
      have hQ_mem : Q ∈ Polynomial.degreeLT ℝ m := by
        rw [Polynomial.mem_degreeLT]
        rcases eq_or_ne Q 0 with hQ0 | hQne
        · rw [hQ0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe m
        · rw [Polynomial.degree_eq_natDegree hQne, Nat.cast_lt]
          by_contra! hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hQne (hQ_coeff Q.natDegree hge)
      have hQ_span : Q ∈ Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦ binomPoly r) := by
        refine Submodule.span_mono ?_ (ih hQ_mem)
        rintro R ⟨r, rfl⟩
        exact ⟨r.castSucc, rfl⟩
      have hbm_span :
          c • binomPoly m ∈ Submodule.span ℝ (Set.range fun r : Fin (m + 1) ↦ binomPoly r) :=
        Submodule.smul_mem _ c (Submodule.subset_span ⟨Fin.last m, rfl⟩)
      have hPQ : P = Q + c • binomPoly m := (sub_add_cancel P (c • binomPoly m)).symm
      rw [hPQ]
      exact Submodule.add_mem _ hQ_span hbm_span

/-- Algebraic falling-factorial moment identity for the binomial weights: for all `n r : ℕ` and
every `p : ℝ`, $\sum_{x=0}^n \binom{n}{x} p^x (1 - p)^{n - x} \binom{x}{r} = \binom{n}{r} p^r$. -/
theorem sum_choose_pow_mul_choose (n r : ℕ) (p : ℝ) :
    ∑ x ∈ Finset.range (n + 1),
      (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (x.choose r : ℝ) =
    (n.choose r : ℝ) * p ^ r := by
  rcases lt_or_ge n r with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxr : x < r := lt_of_lt_of_le (Finset.mem_range.mp hx) hlt
    rw [Nat.choose_eq_zero_of_lt hxr, Nat.cast_zero, mul_zero]
  · have hsplit : n + 1 = r + (n - r + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hlow : ∑ x ∈ Finset.range r,
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (x.choose r : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hx), Nat.cast_zero, mul_zero]
    rw [hlow, zero_add]
    have hterm : ∀ y ∈ Finset.range (n - r + 1),
        (n.choose (r + y) : ℝ) * p ^ (r + y) * (1 - p) ^ (n - (r + y)) *
          ((r + y).choose r : ℝ) =
        ((n.choose r : ℝ) * p ^ r) *
          (p ^ y * (1 - p) ^ (n - r - y) * ((n - r).choose y : ℝ)) := by
      intro y _
      have hchoose : n.choose (r + y) * (r + y).choose r = n.choose r * (n - r).choose y := by
        simpa [Nat.add_sub_cancel_left] using
          (Nat.choose_mul (n := n) (k := r + y) (s := r) (Nat.le_add_right r y))
      have hchooseR :
          (n.choose (r + y) : ℝ) * ((r + y).choose r : ℝ) =
            (n.choose r : ℝ) * ((n - r).choose y : ℝ) := by
        exact_mod_cast hchoose
      have hsub : n - (r + y) = n - r - y := Nat.sub_add_eq n r y
      rw [hsub, pow_add]
      calc
        (n.choose (r + y) : ℝ) * (p ^ r * p ^ y) * (1 - p) ^ (n - r - y) *
            ((r + y).choose r : ℝ) =
          ((n.choose (r + y) : ℝ) * ((r + y).choose r : ℝ)) *
            (p ^ r * p ^ y * (1 - p) ^ (n - r - y)) := by ring
        _ = ((n.choose r : ℝ) * ((n - r).choose y : ℝ)) *
            (p ^ r * p ^ y * (1 - p) ^ (n - r - y)) := by rw [hchooseR]
        _ = ((n.choose r : ℝ) * p ^ r) *
            (p ^ y * (1 - p) ^ (n - r - y) * ((n - r).choose y : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow p (1 - p) (n - r)]
    have hp1 : p + (1 - p) = 1 := by ring
    rw [hp1, one_pow, mul_one]

/-! ### Unique signed basic weight solutions -/

/-- A signed weight vector `w : ℕ → ℝ` is a basic moment solution for `(n, I, p)` if it vanishes
outside `I` and matches the falling-factorial moments $\binom{n}{r} p^r$ of all orders $r < |I|$. -/
def IsSignedMomentSolution (n : ℕ) (I : Finset ℕ) (p : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ s ∉ I, w s = 0) ∧
    ∀ r < I.card, ∑ s ∈ I, w s * (s.choose r : ℝ) = (n.choose r : ℝ) * p ^ r

/-- Definitional characterization of `IsSignedMomentSolution`. -/
theorem isSignedMomentSolution_def (n : ℕ) (I : Finset ℕ) (p : ℝ) (w : ℕ → ℝ) :
    IsSignedMomentSolution n I p w ↔
      (∀ s ∉ I, w s = 0) ∧
        ∀ r < I.card, ∑ s ∈ I, w s * (s.choose r : ℝ) = (n.choose r : ℝ) * p ^ r :=
  Iff.rfl

@[simp, grind =]
theorem isSignedMomentSolution_iff {n : ℕ} {I : Finset ℕ} {p : ℝ} {w : ℕ → ℝ} :
    IsSignedMomentSolution n I p w ↔
      (∀ s ∉ I, w s = 0) ∧
        ∀ r < I.card, ∑ s ∈ I, w s * (s.choose r : ℝ) = (n.choose r : ℝ) * p ^ r :=
  Iff.rfl

private noncomputable def lagrangeCandidate (n : ℕ) (I : Finset ℕ) (p : ℝ) (s : ℕ) : ℝ :=
  if s ∈ I then
    ∑ x ∈ Finset.range (n + 1),
      (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) *
        (Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ)
  else 0

private def nodeEvalSumLinearMap (I : Finset ℕ) (c : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∑ s ∈ I, c s * P.eval (s : ℝ)
  map_add' P Q := by
    simp_rw [Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
  map_smul' a P := by
    simp_rw [Polynomial.eval_smul, smul_eq_mul, ← mul_assoc, mul_comm _ a, mul_assoc,
      ← Finset.mul_sum, RingHom.id_apply]

private lemma sum_mul_eval_eq_zero_of_choose_eq_zero {I : Finset ℕ} {c : ℕ → ℝ}
    (hc : ∀ r < I.card, ∑ s ∈ I, c s * (s.choose r : ℝ) = 0) {P : ℝ[X]}
    (hP : P.degree < I.card) :
    ∑ s ∈ I, c s * P.eval (s : ℝ) = 0 := by
  have hmem : P ∈ Submodule.span ℝ (Set.range fun r : Fin I.card ↦ binomPoly r) := by
    rw [span_binomPoly_eq_degreeLT, Polynomial.mem_degreeLT]
    exact hP
  have hker :
      Submodule.span ℝ (Set.range fun r : Fin I.card ↦ binomPoly r) ≤
        LinearMap.ker (nodeEvalSumLinearMap I c) := by
    rw [Submodule.span_le]
    rintro Q ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ∑ s ∈ I, c s * (binomPoly r).eval (s : ℝ) = 0
    simp_rw [eval_binomPoly_nat]
    exact hc r r.isLt
  exact LinearMap.mem_ker.mp (hker hmem)

private lemma isSignedMomentSolution_lagrangeCandidate (n : ℕ) (I : Finset ℕ) (p : ℝ) :
    IsSignedMomentSolution n I p (lagrangeCandidate n I p) := by
  refine ⟨fun s hs ↦ ite_eq_right hs, fun r hr ↦ ?_⟩
  have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) I := Nat.cast_injective.injOn
  have hdeg : (binomPoly r).degree < I.card := by
    rw [degree_binomPoly]
    exact Nat.cast_lt.mpr hr
  have hinterp : ∀ x : ℕ,
      ∑ s ∈ I, (Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ) * (s.choose r : ℝ) =
        (x.choose r : ℝ) := by
    intro x
    have heq := Lagrange.eq_interpolate (v := (Nat.cast : ℕ → ℝ)) (s := I) hinj hdeg
    have heval := congrArg (Polynomial.eval (x : ℝ)) heq
    rw [eval_binomPoly_nat, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at heval
    rw [heval]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_binomPoly_nat, mul_comm]
  have hcongr : ∑ s ∈ I, lagrangeCandidate n I p s * (s.choose r : ℝ) =
      ∑ s ∈ I, ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) *
          ((Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ) * (s.choose r : ℝ)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [lagrangeCandidate, ite_eq_left hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
  rw [hcongr, Finset.sum_comm]
  have hswap : ∑ x ∈ Finset.range (n + 1),
      ∑ s ∈ I, (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) *
        ((Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ) * (s.choose r : ℝ)) =
      ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (x.choose r : ℝ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum, hinterp x]
  rw [hswap]
  exact sum_choose_pow_mul_choose n r p

/-- For every `n : ℕ`, finite node set `I : Finset ℕ`, and parameter `p : ℝ`, there exists a
unique signed weight vector supported on `I` solving the falling-binomial moment equations of
orders `r < I.card`. -/
theorem existsUnique_signedMomentSolution (n : ℕ) (I : Finset ℕ) (p : ℝ) :
    ∃! w : ℕ → ℝ, IsSignedMomentSolution n I p w := by
  refine ⟨lagrangeCandidate n I p, isSignedMomentSolution_lagrangeCandidate n I p, ?_⟩
  intro w hw
  have hc := isSignedMomentSolution_lagrangeCandidate n I p
  funext s₀
  by_cases hs₀ : s₀ ∈ I
  · have hinj : Set.InjOn (Nat.cast : ℕ → ℝ) I := Nat.cast_injective.injOn
    have hdiff : ∀ r < I.card,
        ∑ s ∈ I, (w s - lagrangeCandidate n I p s) * (s.choose r : ℝ) = 0 := by
      intro r hr
      simp_rw [sub_mul, Finset.sum_sub_distrib, hw.2 r hr, hc.2 r hr, sub_self]
    have hdeg : (Lagrange.basis I (Nat.cast : ℕ → ℝ) s₀).degree < I.card := by
      rw [Lagrange.degree_basis hinj hs₀, Nat.cast_lt]
      exact Nat.pred_lt (Finset.card_ne_zero_of_mem hs₀)
    have hzero := sum_mul_eval_eq_zero_of_choose_eq_zero hdiff hdeg
    rw [← Finset.add_sum_erase _ _ hs₀, Lagrange.eval_basis_self hinj hs₀, mul_one] at hzero
    have herase : ∑ s ∈ I.erase s₀,
        (w s - lagrangeCandidate n I p s) *
          (Lagrange.basis I (Nat.cast : ℕ → ℝ) s₀).eval (s : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rcases Finset.mem_erase.mp hs with ⟨hne, hs_mem⟩
      rw [Lagrange.eval_basis_of_ne hne.symm hs_mem, mul_zero]
    rw [herase, add_zero, sub_eq_zero] at hzero
    exact hzero
  · rw [hw.1 s₀ hs₀, hc.1 s₀ hs₀]

/-- The unique signed basic weight vector $w^I(p) : \mathbb{N} \to \mathbb{R}$ supported on `I`
that matches the falling-factorial moments $\binom{n}{r} p^r$ for all $r < |I|$. -/
noncomputable def basicWeight (n : ℕ) (I : Finset ℕ) (p : ℝ) : ℕ → ℝ :=
  (existsUnique_signedMomentSolution n I p).choose

/-- Definitional unfolding of `basicWeight` via `existsUnique_signedMomentSolution`. -/
theorem basicWeight_def (n : ℕ) (I : Finset ℕ) (p : ℝ) :
    basicWeight n I p = (existsUnique_signedMomentSolution n I p).choose := by
  rfl

/-- `basicWeight n I p` satisfies `IsSignedMomentSolution n I p`. -/
theorem isSignedMomentSolution_basicWeight (n : ℕ) (I : Finset ℕ) (p : ℝ) :
    IsSignedMomentSolution n I p (basicWeight n I p) :=
  (existsUnique_signedMomentSolution n I p).choose_spec.1

/-- Any signed moment solution supported on `I` coincides with `basicWeight n I p`. -/
theorem eq_basicWeight_of_isSignedMomentSolution {n : ℕ} {I : Finset ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hw : IsSignedMomentSolution n I p w) :
    w = basicWeight n I p :=
  (existsUnique_signedMomentSolution n I p).choose_spec.2 w hw

@[simp]
theorem basicWeight_eq_zero_of_notMem {n : ℕ} {I : Finset ℕ} {p : ℝ} {s : ℕ} (hs : s ∉ I) :
    basicWeight n I p s = 0 :=
  (isSignedMomentSolution_basicWeight n I p).1 s hs

/-- For every order `r < I.card`, the basic weights on `I` match the falling-factorial moment
$\binom{n}{r} p^r$. -/
theorem sum_basicWeight_choose_eq {n : ℕ} {I : Finset ℕ} {p : ℝ} {r : ℕ} (hr : r < I.card) :
    ∑ s ∈ I, basicWeight n I p s * (s.choose r : ℝ) = (n.choose r : ℝ) * p ^ r :=
  (isSignedMomentSolution_basicWeight n I p).2 r hr

/-- Whenever `I` is nonempty, the basic weights on `I` sum to `1`. -/
theorem sum_basicWeight_eq_one {n : ℕ} {I : Finset ℕ} {p : ℝ} (hI : I.Nonempty) :
    ∑ s ∈ I, basicWeight n I p s = 1 := by
  simpa using sum_basicWeight_choose_eq (n := n) (p := p) hI.card_pos

/-- Range-sum uniqueness characterization of `basicWeight`: if `I ⊆ {0, …, n}` has cardinality
`k + 1` and `w` vanishes outside `I` while matching the falling-factorial moments summed over
`{0, …, n}` for all `r ≤ k`, then `w = basicWeight n I p`. -/
theorem eq_basicWeight_of_moment_range {n k : ℕ} {I : Finset ℕ} {p : ℝ} {w : ℕ → ℝ}
    (hcard : I.card = k + 1) (hsub : ∀ s ∈ I, s ≤ n) (hsupp : ∀ s ∉ I, w s = 0)
    (hmom : ∀ r ≤ k,
      ∑ s ∈ Finset.range (n + 1), w s * (s.choose r : ℝ) = (n.choose r : ℝ) * p ^ r) :
    w = basicWeight n I p := by
  apply eq_basicWeight_of_isSignedMomentSolution
  refine ⟨hsupp, fun r hr ↦ ?_⟩
  have hrk : r ≤ k := by omega
  have hIsub : I ⊆ Finset.range (n + 1) := fun s hs ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub s hs))
  rw [Finset.sum_subset hIsub (fun s _ hs ↦ by rw [hsupp s hs, zero_mul])]
  exact hmom r hrk

/-- When `I ⊆ {0, …, n}` has cardinality `k + 1`, summing `basicWeight n I p` against
$\binom{s}{r}$ over `Finset.range (n + 1)` yields $\binom{n}{r} p^r$ for every `r ≤ k`. -/
theorem sum_range_basicWeight_choose_eq {n k : ℕ} {I : Finset ℕ} {p : ℝ} {r : ℕ}
    (hcard : I.card = k + 1) (hsub : ∀ s ∈ I, s ≤ n) (hr : r ≤ k) :
    ∑ s ∈ Finset.range (n + 1), basicWeight n I p s * (s.choose r : ℝ) =
      (n.choose r : ℝ) * p ^ r := by
  have hIsub : I ⊆ Finset.range (n + 1) := fun s hs ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub s hs))
  rw [← Finset.sum_subset hIsub (fun s _ hs ↦ by rw [basicWeight_eq_zero_of_notMem hs, zero_mul])]
  exact sum_basicWeight_choose_eq (by omega)

/-- Exact polynomial moment-matching identity: for every polynomial `P : ℝ[X]` with
`P.degree < I.card`, integrating `P` against `basicWeight n I p` on `I` agrees with its
binomial expectation sum over `0, …, n`. -/
theorem sum_basicWeight_eval_eq_sum_binom {n : ℕ} {I : Finset ℕ} {p : ℝ} {P : ℝ[X]}
    (hP : P.degree < I.card) :
    ∑ s ∈ I, basicWeight n I p s * P.eval (s : ℝ) =
      ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * P.eval (x : ℝ) := by
  let binomMap : ℝ[X] →ₗ[ℝ] ℝ :=
    nodeEvalSumLinearMap (Finset.range (n + 1))
      (fun x ↦ (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x))
  let diffMap : ℝ[X] →ₗ[ℝ] ℝ := nodeEvalSumLinearMap I (basicWeight n I p) - binomMap
  have hmem : P ∈ Submodule.span ℝ (Set.range fun r : Fin I.card ↦ binomPoly r) := by
    rw [span_binomPoly_eq_degreeLT, Polynomial.mem_degreeLT]
    exact hP
  have hker :
      Submodule.span ℝ (Set.range fun r : Fin I.card ↦ binomPoly r) ≤ LinearMap.ker diffMap := by
    rw [Submodule.span_le]
    rintro Q ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    change ∑ s ∈ I, basicWeight n I p s * (binomPoly r).eval (s : ℝ) =
      ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (binomPoly r).eval (x : ℝ)
    simp_rw [eval_binomPoly_nat]
    rw [sum_basicWeight_choose_eq r.isLt, sum_choose_pow_mul_choose]
  have hzero : diffMap P = 0 := LinearMap.mem_ker.mp (hker hmem)
  exact sub_eq_zero.mp hzero

/-- Convenience specialization of `sum_basicWeight_eval_eq_sum_binom` assuming
`P.natDegree < I.card`. -/
theorem sum_basicWeight_eval_eq_sum_binom_of_natDegree_lt {n : ℕ} {I : Finset ℕ} {p : ℝ}
    {P : ℝ[X]} (hP : P.natDegree < I.card) :
    ∑ s ∈ I, basicWeight n I p s * P.eval (s : ℝ) =
      ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * P.eval (x : ℝ) :=
  sum_basicWeight_eval_eq_sum_binom
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr hP))

/-- Lagrange-basis representation of the basic weight at a node `s ∈ I`:
$w_s^I(p) = \sum_{x=0}^n \binom{n}{x} p^x (1 - p)^{n - x} L_s^I(x)$. -/
theorem basicWeight_eq_sum_binom_lagrange {n : ℕ} {I : Finset ℕ} {p : ℝ} {s : ℕ} (hs : s ∈ I) :
    basicWeight n I p s =
      ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) *
          (Lagrange.basis I (Nat.cast : ℕ → ℝ) s).eval (x : ℝ) := by
  have heq : lagrangeCandidate n I p = basicWeight n I p :=
    eq_basicWeight_of_isSignedMomentSolution (isSignedMomentSolution_lagrangeCandidate n I p)
  rw [← heq, lagrangeCandidate, ite_eq_left hs]

/-! ### Feasibility predicates and parameter sets -/

/-- A node set `I` is feasible at parameter `p` for count size `n` if all basic weights on `I`
are nonnegative. -/
def IsFeasibleAt (n : ℕ) (I : Finset ℕ) (p : ℝ) : Prop :=
  ∀ s ∈ I, 0 ≤ basicWeight n I p s

/-- Definitional characterization of `IsFeasibleAt`. -/
theorem isFeasibleAt_def (n : ℕ) (I : Finset ℕ) (p : ℝ) :
    IsFeasibleAt n I p ↔ ∀ s ∈ I, 0 ≤ basicWeight n I p s :=
  Iff.rfl

@[simp, grind =]
theorem isFeasibleAt_iff {n : ℕ} {I : Finset ℕ} {p : ℝ} :
    IsFeasibleAt n I p ↔ ∀ s ∈ I, 0 ≤ basicWeight n I p s :=
  Iff.rfl

/-- The interior feasibility set $\mathcal{F}^\circ(I) = \{p \in (0, 1) : w_s^I(p) \ge 0
\text{ for all } s \in I\}$. -/
def interiorFeasibleSet (n : ℕ) (I : Finset ℕ) : Set ℝ :=
  {p : ℝ | p ∈ Set.Ioo (0 : ℝ) 1 ∧ IsFeasibleAt n I p}

/-- Definitional unfolding of `interiorFeasibleSet`. -/
theorem interiorFeasibleSet_def (n : ℕ) (I : Finset ℕ) :
    interiorFeasibleSet n I = {p : ℝ | p ∈ Set.Ioo (0 : ℝ) 1 ∧ IsFeasibleAt n I p} := by
  rfl

@[simp, grind =]
theorem mem_interiorFeasibleSet_iff {n : ℕ} {I : Finset ℕ} {p : ℝ} :
    p ∈ interiorFeasibleSet n I ↔ p ∈ Set.Ioo (0 : ℝ) 1 ∧ IsFeasibleAt n I p :=
  Iff.rfl

/-- The full closed-interval feasibility set $\{p \in [0, 1] : w_s^I(p) \ge 0
\text{ for all } s \in I\}$. -/
def fullFeasibleSet (n : ℕ) (I : Finset ℕ) : Set ℝ :=
  {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsFeasibleAt n I p}

/-- Definitional unfolding of `fullFeasibleSet`. -/
theorem fullFeasibleSet_def (n : ℕ) (I : Finset ℕ) :
    fullFeasibleSet n I = {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsFeasibleAt n I p} := by
  rfl

@[simp, grind =]
theorem mem_fullFeasibleSet_iff {n : ℕ} {I : Finset ℕ} {p : ℝ} :
    p ∈ fullFeasibleSet n I ↔ p ∈ Set.Icc (0 : ℝ) 1 ∧ IsFeasibleAt n I p :=
  Iff.rfl

/-! ### Even-$k$ paired bases and node reflection -/

/-- A finite node set `I` is an even-$k$ paired dual-feasible basis on `{0, …, n}` if `k` is even,
`k < n`, and `I` consists of `n` together with `k / 2` well-separated consecutive pairs
`{a j, a j + 1} ⊆ {0, …, n - 1}` satisfying `a i + 2 ≤ a j` for `i < j`. -/
def IsPairedBasis (n k : ℕ) (I : Finset ℕ) : Prop :=
  Even k ∧ k < n ∧
    ∃ a : Fin (k / 2) → ℕ,
      (∀ i j : Fin (k / 2), i < j → a i + 2 ≤ a j) ∧
      (∀ j : Fin (k / 2), a j + 1 < n) ∧
      I = insert n (Finset.univ.biUnion fun j ↦ {a j, a j + 1})

/-- Definitional characterization of `IsPairedBasis`. -/
theorem isPairedBasis_def (n k : ℕ) (I : Finset ℕ) :
    IsPairedBasis n k I ↔
      Even k ∧ k < n ∧
        ∃ a : Fin (k / 2) → ℕ,
          (∀ i j : Fin (k / 2), i < j → a i + 2 ≤ a j) ∧
          (∀ j : Fin (k / 2), a j + 1 < n) ∧
          I = insert n (Finset.univ.biUnion fun j ↦ {a j, a j + 1}) :=
  Iff.rfl

@[simp, grind =]
theorem isPairedBasis_iff {n k : ℕ} {I : Finset ℕ} :
    IsPairedBasis n k I ↔
      Even k ∧ k < n ∧
        ∃ a : Fin (k / 2) → ℕ,
          (∀ i j : Fin (k / 2), i < j → a i + 2 ≤ a j) ∧
          (∀ j : Fin (k / 2), a j + 1 < n) ∧
          I = insert n (Finset.univ.biUnion fun j ↦ {a j, a j + 1}) :=
  Iff.rfl

/-- Equivalence between pairwise gap `2` separation `a i + 2 ≤ a j` for all `i < j` and the
adjacent-index condition `a j + 2 ≤ a (j + 1)` on `Fin m`. -/
theorem forall_lt_add_two_le_iff {m : ℕ} {a : Fin m → ℕ} :
    (∀ i j : Fin m, i < j → a i + 2 ≤ a j) ↔
      ∀ (j : Fin m) (h : j.val + 1 < m), a j + 2 ≤ a ⟨j.val + 1, h⟩ := by
  refine ⟨fun h j hj ↦ h j ⟨j.val + 1, hj⟩ (Nat.lt_succ_self j.val), fun hstep i j hij ↦ ?_⟩
  have haux : ∀ (d : ℕ) (hd : i.val + 1 + d < m), a i + 2 ≤ a ⟨i.val + 1 + d, hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa only [Nat.add_zero] using hstep i hd
    | succ d ih =>
      intro hd
      have hd' : i.val + 1 + d < m := by omega
      have h1 := ih hd'
      have h2 := hstep ⟨i.val + 1 + d, hd'⟩ hd
      have hidx :
          (⟨(⟨i.val + 1 + d, hd'⟩ : Fin m).val + 1, hd⟩ : Fin m) = ⟨i.val + 1 + (d + 1), hd⟩ := by
        ext
        dsimp
        omega
      rw [hidx] at h2
      omega
  have hij_val : i.val + 1 ≤ j.val := hij
  have hlt : i.val + 1 + (j.val - (i.val + 1)) < m := by omega
  have heq : (⟨i.val + 1 + (j.val - (i.val + 1)), hlt⟩ : Fin m) = j := by
    ext
    dsimp
    omega
  simpa only [heq] using haux (j.val - (i.val + 1)) hlt

/-- If `IsPairedBasis n k I` holds, then `k` is even. -/
theorem IsPairedBasis.even {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) : Even k :=
  hI.1

/-- If `IsPairedBasis n k I` holds, then `k < n`. -/
theorem IsPairedBasis.lt {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) : k < n :=
  hI.2.1

/-- Every paired basis `I` on `{0, …, n}` contains the distinguished upper endpoint `n`. -/
theorem IsPairedBasis.mem_last {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) : n ∈ I := by
  rcases hI with ⟨_, _, _, _, _, rfl⟩
  exact Finset.mem_insert_self n _

private lemma paired_biUnion_lt {n m : ℕ} {a : Fin m → ℕ} (hbound : ∀ j : Fin m, a j + 1 < n) :
    ∀ s ∈ (Finset.univ : Finset (Fin m)).biUnion (fun j ↦ ({a j, a j + 1} : Finset ℕ)),
      s < n := by
  intro s hs
  rcases Finset.mem_biUnion.mp hs with ⟨j, _, hsj⟩
  have hj := hbound j
  rcases Finset.mem_insert.mp hsj with rfl | hsj'
  · omega
  · rw [Finset.mem_singleton.mp hsj']
    exact hj

/-- Every element of a paired basis `I` on `{0, …, n}` is at most `n`. -/
theorem IsPairedBasis.le_last {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) :
    ∀ s ∈ I, s ≤ n := by
  rcases hI with ⟨_, _, a, _, hbound, rfl⟩
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl | hsJ
  · exact le_rfl
  · exact (paired_biUnion_lt hbound s hsJ).le

/-- Every node in `I.erase n` of a paired basis `I` is strictly less than `n`. -/
theorem IsPairedBasis.lt_of_mem_erase {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) :
    ∀ s ∈ I.erase n, s < n := by
  intro s hs
  rcases Finset.mem_erase.mp hs with ⟨hne, hsI⟩
  exact lt_of_le_of_ne (hI.le_last s hsI) hne

/-- Re-inserting `n` into `I.erase n` recovers a paired basis `I`. -/
theorem IsPairedBasis.insert_erase {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) :
    insert n (I.erase n) = I :=
  Finset.insert_erase hI.mem_last

/-- Removing the distinguished endpoint `n` from an even-$k$ paired basis leaves `k` nodes. -/
theorem IsPairedBasis.card_erase {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) :
    (I.erase n).card = k := by
  rcases hI with ⟨⟨m, hkm⟩, _, a, hsep, hbound, rfl⟩
  let J : Finset ℕ := Finset.univ.biUnion fun j ↦ {a j, a j + 1}
  have hnJ : n ∉ J := fun hn ↦ Nat.lt_irrefl n (paired_biUnion_lt hbound n hn)
  rw [Finset.erase_insert hnJ]
  have hdisj :
      (Set.univ : Set (Fin (k / 2))).PairwiseDisjoint
        (fun j : Fin (k / 2) ↦ ({a j, a j + 1} : Finset ℕ)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have hxi_le : x ≤ a i + 1 := by
      rcases Finset.mem_insert.mp hxi with rfl | hx'
      · omega
      · rw [Finset.mem_singleton.mp hx']
    have hxj_le : x ≤ a j + 1 := by
      rcases Finset.mem_insert.mp hxj with rfl | hx'
      · omega
      · rw [Finset.mem_singleton.mp hx']
    have hxi_ge : a i ≤ x := by
      rcases Finset.mem_insert.mp hxi with rfl | hx'
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hx']; omega
    have hxj_ge : a j ≤ x := by
      rcases Finset.mem_insert.mp hxj with rfl | hx'
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hx']; omega
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hgap := hsep i j hlt
      omega
    · have hgap := hsep j i hgt
      omega
  have hcardJ : J.card = ∑ j : Fin (k / 2), ({a j, a j + 1} : Finset ℕ).card :=
    Finset.card_biUnion (by simpa using hdisj)
  have hpair : ∀ j : Fin (k / 2), ({a j, a j + 1} : Finset ℕ).card = 2 := fun j ↦
    Finset.card_pair (by omega)
  rw [hcardJ]
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Every even-$k$ paired basis has cardinality `k + 1`. -/
theorem IsPairedBasis.card {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) :
    I.card = k + 1 := by
  rw [← hI.insert_erase, Finset.card_insert_of_notMem (Finset.notMem_erase n I), hI.card_erase]

/-- Every paired basis is nonempty. -/
theorem IsPairedBasis.nonempty {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) :
    I.Nonempty :=
  ⟨n, hI.mem_last⟩

/-- Whenever `k` is even and `k < n`, the class of paired bases `IsPairedBasis n k` is nonempty
(witnessed by consecutive initial pairs `{2j, 2j + 1}` together with `n`). -/
theorem exists_isPairedBasis {n k : ℕ} (hk : Even k) (hkn : k < n) :
    ∃ I : Finset ℕ, IsPairedBasis n k I := by
  rcases hk with ⟨m, rfl⟩
  let a : Fin ((m + m) / 2) → ℕ := fun j ↦ 2 * j.val
  refine ⟨insert n (Finset.univ.biUnion fun j ↦ {a j, a j + 1}),
    ⟨m, rfl⟩, hkn, a, ?_, ?_, rfl⟩
  · intro i j hij
    have hij' : i.val + 1 ≤ j.val := hij
    dsimp only [a]
    omega
  · intro j
    have hj : j.val < (m + m) / 2 := j.isLt
    dsimp only [a]
    omega

/-- For fixed `n` and `k`, there are only finitely many paired bases `I` satisfying
`IsPairedBasis n k I`. -/
theorem finite_isPairedBasis (n k : ℕ) : {I : Finset ℕ | IsPairedBasis n k I}.Finite := by
  refine ((Finset.range (n + 1)).powerset.finite_toSet).subset fun I hI ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro s hs
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hI.le_last s hs))

/-- Reflection of interior support nodes on `{0, …, n - 1}` sending `s ↦ n - 1 - s`. -/
def reflectNodes (n : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J.image (fun s ↦ n - 1 - s)

/-- Definitional unfolding of `reflectNodes`. -/
theorem reflectNodes_def (n : ℕ) (J : Finset ℕ) :
    reflectNodes n J = J.image (fun s ↦ n - 1 - s) := by
  rfl

/-- Reflection $I^* = (I \setminus \{n\})^* \cup \{n\}$ of a basis `I` fixing the endpoint `n`
and reflecting the remaining nodes by `s ↦ n - 1 - s`. -/
def reflectBasis (n : ℕ) (I : Finset ℕ) : Finset ℕ :=
  insert n (reflectNodes n (I.erase n))

/-- Definitional unfolding of `reflectBasis`. -/
theorem reflectBasis_def (n : ℕ) (I : Finset ℕ) :
    reflectBasis n I = insert n (reflectNodes n (I.erase n)) := by
  rfl

/-- Characterization of membership in `reflectNodes n J` when every node of `J` lies in
`{0, …, n - 1}`. -/
theorem mem_reflectNodes_iff {n : ℕ} {J : Finset ℕ} (hJ : ∀ s ∈ J, s < n) {t : ℕ} :
    t ∈ reflectNodes n J ↔ t < n ∧ n - 1 - t ∈ J := by
  rw [reflectNodes_def, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsn : s < n := hJ s hs
    have hsub : n - 1 - (n - 1 - s) = s := by omega
    exact ⟨by omega, hsub.symm ▸ hs⟩
  · rintro ⟨ht, hmem⟩
    exact ⟨n - 1 - t, hmem, by omega⟩

/-- Reflecting an adjacent pair `{a, a + 1} ⊆ {0, …, n - 1}` yields `{n - a - 2, n - a - 1}`. -/
theorem reflectNodes_pair {n a : ℕ} (ha : a + 1 < n) :
    reflectNodes n {a, a + 1} = {n - a - 2, n - a - 1} := by
  rw [reflectNodes_def, Finset.image_insert, Finset.image_singleton, Finset.pair_comm]
  have h1 : n - 1 - a = n - a - 1 := by omega
  have h2 : n - 1 - (a + 1) = n - a - 2 := by omega
  rw [h1, h2]

/-- `reflectNodes n` preserves cardinality on subsets of `{0, …, n - 1}`. -/
theorem card_reflectNodes {n : ℕ} {J : Finset ℕ} (hJ : ∀ s ∈ J, s < n) :
    (reflectNodes n J).card = J.card := by
  rw [reflectNodes_def]
  refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ heq ↦ ?_
  have h₁ := hJ s₁ hs₁
  have h₂ := hJ s₂ hs₂
  omega

/-- `reflectNodes n` is an involution on subsets of `{0, …, n - 1}`. -/
theorem reflectNodes_reflectNodes {n : ℕ} {J : Finset ℕ} (hJ : ∀ s ∈ J, s < n) :
    reflectNodes n (reflectNodes n J) = J := by
  have hJ' : ∀ t ∈ reflectNodes n J, t < n := fun t ht ↦ (mem_reflectNodes_iff hJ).mp ht |>.1
  ext s
  rw [mem_reflectNodes_iff hJ', mem_reflectNodes_iff hJ]
  constructor
  · rintro ⟨hs, _, hmem⟩
    have hsub : n - 1 - (n - 1 - s) = s := by omega
    rwa [hsub] at hmem
  · intro hs
    have hsn : s < n := hJ s hs
    have hsub : n - 1 - (n - 1 - s) = s := by omega
    exact ⟨hsn, by omega, hsub.symm ▸ hs⟩

@[simp]
theorem mem_last_reflectBasis (n : ℕ) (I : Finset ℕ) : n ∈ reflectBasis n I :=
  Finset.mem_insert_self n _

/-- Erasing `n` from `reflectBasis n I` yields `reflectNodes n (I.erase n)` whenever all nodes
of `I.erase n` are strictly less than `n`. -/
theorem erase_last_reflectBasis {n : ℕ} {I : Finset ℕ} (hI : ∀ s ∈ I.erase n, s < n) :
    (reflectBasis n I).erase n = reflectNodes n (I.erase n) := by
  rw [reflectBasis_def, Finset.erase_insert]
  intro hn
  exact Nat.lt_irrefl n ((mem_reflectNodes_iff hI).mp hn).1

/-- `reflectBasis n` is an involution on finite subsets of `{0, …, n}` containing `n`. -/
theorem reflectBasis_reflectBasis {n : ℕ} {I : Finset ℕ} (hn : n ∈ I) (hI : ∀ s ∈ I, s ≤ n) :
    reflectBasis n (reflectBasis n I) = I := by
  have hIt : ∀ s ∈ I.erase n, s < n := fun s hs ↦
    lt_of_le_of_ne (hI s (Finset.mem_of_mem_erase hs)) (Finset.mem_erase.mp hs).1
  rw [reflectBasis_def, erase_last_reflectBasis hIt, reflectNodes_reflectNodes hIt,
    Finset.insert_erase hn]

private lemma reflectBasis_eq_image {n : ℕ} {I : Finset ℕ} (hn : n ∈ I) :
    reflectBasis n I = I.image (fun s ↦ if s = n then n else n - 1 - s) := by
  ext t
  rw [reflectBasis_def, reflectNodes_def, Finset.mem_insert, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨t, hn, ite_eq_left rfl⟩
    · rcases Finset.mem_erase.mp hs with ⟨hne, hsI⟩
      exact ⟨s, hsI, ite_eq_right hne⟩
  · rintro ⟨s, hsI, rfl⟩
    by_cases hsn : s = n
    · exact Or.inl (by simp [hsn])
    · exact Or.inr ⟨s, Finset.mem_erase.mpr ⟨hsn, hsI⟩, by simp [hsn]⟩

/-- `reflectBasis n` preserves the cardinality of set differences between finite subsets of
`{0, …, n}` containing `n`. -/
theorem card_sdiff_reflectBasis {n : ℕ} {I₁ I₂ : Finset ℕ}
    (hn₁ : n ∈ I₁) (hn₂ : n ∈ I₂) (h₁ : ∀ s ∈ I₁, s ≤ n) (h₂ : ∀ s ∈ I₂, s ≤ n) :
    (reflectBasis n I₁ \ reflectBasis n I₂).card = (I₁ \ I₂).card := by
  let f : ℕ → ℕ := fun s ↦ if s = n then n else n - 1 - s
  have hinj : Set.InjOn f {s : ℕ | s ≤ n} := by
    intro a ha b hb hab
    change (if a = n then n else n - 1 - a) = (if b = n then n else n - 1 - b) at hab
    have ha_le : a ≤ n := ha
    have hb_le : b ≤ n := hb
    by_cases han : a = n <;> by_cases hbn : b = n <;> simp only [han, hbn, ↓reduceIte] at hab <;>
      omega
  rw [reflectBasis_eq_image hn₁, reflectBasis_eq_image hn₂]
  have hsdiff : I₁.image f \ I₂.image f = (I₁ \ I₂).image f := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs₁, rfl⟩, hnot⟩
      exact ⟨s, ⟨hs₁, fun hs₂ ↦ hnot ⟨s, hs₂, rfl⟩⟩, rfl⟩
    · rintro ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
      refine ⟨⟨s, hs₁, rfl⟩, ?_⟩
      rintro ⟨u, hu₂, huf⟩
      exact hs₂ (hinj (h₂ u hu₂) (h₁ s hs₁) huf ▸ hu₂)
  rw [hsdiff]
  exact Finset.card_image_of_injOn (hinj.mono fun s hs ↦ h₁ s (Finset.sdiff_subset hs))

/-- The reflection `reflectBasis n` preserves the class `IsPairedBasis n k` of even-$k$ paired
bases, reversing the order of the `k / 2` pairs via `{a, a + 1} ↦ {n - a - 2, n - a - 1}`. -/
theorem IsPairedBasis.reflectBasis {n k : ℕ} {I : Finset ℕ} (hI : IsPairedBasis n k I) :
    IsPairedBasis n k (_root_.Papers.arxiv_2609_25595.reflectBasis n I) := by
  rcases hI with ⟨heven, hkn, a, hsep, hbound, rfl⟩
  let J : Finset ℕ := Finset.univ.biUnion fun j ↦ {a j, a j + 1}
  have hnJ : n ∉ J := fun hn ↦ Nat.lt_irrefl n (paired_biUnion_lt hbound n hn)
  let a' : Fin (k / 2) → ℕ := fun j ↦ n - a j.rev - 2
  refine ⟨heven, hkn, a', ?_, ?_, ?_⟩
  · intro i j hij
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hgap := hsep j.rev i.rev hrev
    have hbi := hbound i.rev
    dsimp only [a']
    omega
  · intro j
    have hbj := hbound j.rev
    dsimp only [a']
    omega
  · rw [_root_.Papers.arxiv_2609_25595.reflectBasis_def, Finset.erase_insert hnJ, reflectNodes_def]
    dsimp only [J]
    rw [Finset.biUnion_image]
    congr 1
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ht⟩
      refine ⟨j.rev, ?_⟩
      have hpair := reflectNodes_pair (hbound j)
      rw [reflectNodes_def] at hpair
      rw [hpair] at ht
      have hbj := hbound j
      have ha1 : a' j.rev = n - a j - 2 := by simp [a']
      have ha2 : a' j.rev + 1 = n - a j - 1 := by
        rw [ha1]
        omega
      rwa [ha2, ha1]
    · rintro ⟨j, ht⟩
      refine ⟨j.rev, ?_⟩
      have hpair := reflectNodes_pair (hbound j.rev)
      rw [reflectNodes_def] at hpair
      rw [hpair]
      have hbj := hbound j.rev
      have ha1 : a' j = n - a j.rev - 2 := rfl
      have ha2 : a' j + 1 = n - a j.rev - 1 := by
        rw [ha1]
        omega
      rwa [← ha1, ← ha2]

end Papers.arxiv_2609_25595

end
