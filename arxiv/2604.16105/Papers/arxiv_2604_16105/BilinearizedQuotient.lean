module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.BilinearizedPolys

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

/-!
# Quotient Space $\mathscr{M}_{q, L}[X, Y] / U_{X, Y}$ and Evaluation Isomorphism

This module formalizes the second half of Subsection 3.1 (Equation (2), Lemma 3.5,
Proposition 3.6, and Example 3.7) of Eimear Byrne, Alain Couvreur, and Lucien François,
*"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Reduction Subspace $U_{X, Y}$ and Basis (Equation (2) & Lemma 3.5)**:
   - Modulo-$n$ exponent reduction `reduceBivarMod` and canonical reduced embedding
     `embedReducedBivar`.
   - The reduction subspace `subspaceUXY` ($U_{X, Y}$), together with explicit substitution maps
     `substXFrobSub` ($f \mapsto f(X^{q^n} - X, Y)$) and `substYFrobSub` ($g \mapsto g(X, Y^{q^n} -
     Y)$) and the span identity $U_{X, Y} = \mathrm{im}(\mathrm{subst}_X) +
     \mathrm{im}(\mathrm{subst}_Y)$ (`subspaceUXY_eq_sup_range`).
   - The $L$-basis $\{\overline{X^{q^{i_1}} Y^{q^{i_2}}} : i \in \llbracket 0, n-1\rrbracket^2\}$
     of $\mathscr{M}_{q, L}[X, Y] / U_{X, Y}$ (`quotBasis`, Lemma 3.5) and reduced coset support
     `quotSupp`.

2. **Evaluation Isomorphism (Proposition 3.6 & Example 3.7)**:
   - Linear isomorphisms `isoI1` ($I_1$), `isoI2` ($I_2(K) = M(\alpha)^\top K M(\alpha)$), and
     `quotEvalEquiv` ($\mathrm{ev} = I_2 \circ I_1$) mapping $\overline{f(X, Y)}$ to
     $(f(\alpha_{i_1}, \alpha_{i_2}))_{i_1, i_2}$.
   - Concrete verification of Example 3.7 over $\mathbb{F}_8 = \mathbb{F}_2(b)$ ($b^3 = b + 1$),
     establishing $I_1(\overline{f})$, the normal basis $\alpha = (a, a^2, a^4)$ ($a = b^3$), the
     exact evaluation matrix `example3_7_ev`, and a counterexample to the printed evaluation matrix
     in Example 3.7 (documented in `## Formalization Notes` in
     `Papers/arxiv_2604_16105/README.md`), along with an inhabited $\mathbb{F}_8$ field witness.

## Main declarations

- `Papers.arxiv_2604_16105.reduceBivarMod`, `Papers.arxiv_2604_16105.embedReducedBivar`,
  `Papers.arxiv_2604_16105.substXFrobSub`, `Papers.arxiv_2604_16105.substYFrobSub`,
  `Papers.arxiv_2604_16105.subspaceUXY`, `Papers.arxiv_2604_16105.subspaceUXY_eq_sup_range`
- `Papers.arxiv_2604_16105.quotUXYEquivFun`, `Papers.arxiv_2604_16105.quotBasis`,
  `Papers.arxiv_2604_16105.quotSupp`
- `Papers.arxiv_2604_16105.isoI1`, `Papers.arxiv_2604_16105.isoI2`,
  `Papers.arxiv_2604_16105.evalBilinearMatrixMap`,
  `Papers.arxiv_2604_16105.subspaceUXY_le_ker_evalBilinearMatrixMap`,
  `Papers.arxiv_2604_16105.quotEvalMap`, `Papers.arxiv_2604_16105.quotEvalEquiv`,
  `Papers.arxiv_2604_16105.quotEvalEquiv_eq_comp`
- `Papers.arxiv_2604_16105.example3_7_poly`, `Papers.arxiv_2604_16105.example3_7_I1`,
  `Papers.arxiv_2604_16105.example3_7_normalBasis`, `Papers.arxiv_2604_16105.example3_7_ev`,
  `Papers.arxiv_2604_16105.example3_7_ev_counterexample`,
  `Papers.arxiv_2604_16105.exists_field_example3_7`

## Source correspondence

- Equation (2): `subspaceUXY`, `substXFrobSub`, `substYFrobSub`,
  `subspaceUXY_eq_sup_range`.
- Lemma 3.5: `quotBasis`, `quotSupp`.
- Proposition 3.6: `isoI1`, `isoI2`, `evalBilinearMatrixMap`,
  `subspaceUXY_le_ker_evalBilinearMatrixMap`, `quotEvalMap`, `quotEvalEquiv`,
  `quotEvalEquiv_eq_comp`, `quotEvalEquiv_mk_apply`.
- Example 3.7 (lines 394–406): `example3_7_I1`, `example3_7_normalBasis`, `example3_7_ev`,
  `example3_7_ev_counterexample`.

## Formalization Notes

- In Example 3.7 (lines 401–405), all nine entries of the printed matrix for
  $\mathrm{ev}(\overline{f(X, Y)})$ with $b^3 = b + 1$, $a = b^3$, and $\alpha = (a, a^2, a^4)$
  differ from the true evaluation matrix (see `example3_7_ev`, `example3_7_ev_counterexample`,
  and `## Formalization Notes` in `Papers/arxiv_2604_16105/README.md`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_16105

section QuotientAndEvaluation

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (L) in
/-- Reduction map $\mathscr{M}_{q, L}[X, Y] \toₗ[L] (\mathrm{Fin}\ n \times \mathrm{Fin}\ n \to L)$
reducing partial $q$-degrees modulo $n$: $X^{q^a} Y^{q^b} \mapsto
X^{q^{a \bmod n}} Y^{q^{b \bmod n}}$. -/
noncomputable def reduceBivarMod (n : ℕ) [NeZero n] :
    BilinearizedPoly L →ₗ[L] (Fin n × Fin n → L) :=
  Finsupp.lsum L fun s : ℕ × ℕ ↦
    LinearMap.pi fun p : Fin n × Fin n ↦
      if (⟨s.1 % n, Nat.mod_lt s.1 (NeZero.pos n)⟩,
          ⟨s.2 % n, Nat.mod_lt s.2 (NeZero.pos n)⟩) = p then
        LinearMap.id
      else 0

@[simp] lemma reduceBivarMod_single {n : ℕ} [NeZero n] (s : ℕ × ℕ) (c : L) (p : Fin n × Fin n) :
    reduceBivarMod L n (Finsupp.single s c) p =
      if (⟨s.1 % n, Nat.mod_lt s.1 (NeZero.pos n)⟩,
          ⟨s.2 % n, Nat.mod_lt s.2 (NeZero.pos n)⟩) = p then c else 0 := by
  unfold reduceBivarMod
  rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by ext; simp)]
  change (if (⟨s.1 % n, Nat.mod_lt s.1 (NeZero.pos n)⟩,
      ⟨s.2 % n, Nat.mod_lt s.2 (NeZero.pos n)⟩) = p then LinearMap.id else 0) c = _
  split_ifs <;> rfl

variable (L) in
/-- Canonical section $(\mathrm{Fin}\ n \times \mathrm{Fin}\ n \to L) \toₗ[L]
\mathscr{M}_{q, L}[X, Y]$ embedding reduced representatives with partial $q$-degrees $< n$. -/
noncomputable def embedReducedBivar (n : ℕ) :
    (Fin n × Fin n → L) →ₗ[L] BilinearizedPoly L where
  toFun g := ∑ p : Fin n × Fin n, Finsupp.single (p.1.val, p.2.val) (g p)
  map_add' g₁ g₂ := by
    simp [Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← smul_eq_mul, ← Finsupp.smul_single]

@[simp] lemma reduceBivarMod_embedReducedBivar {n : ℕ} [NeZero n] (g : Fin n × Fin n → L) :
    reduceBivarMod L n (embedReducedBivar L n g) = g := by
  ext ⟨i₁, i₂⟩
  simp only [embedReducedBivar, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Finset.sum_apply,
    reduceBivarMod_single]
  have hmod : ∀ p : Fin n × Fin n,
      ((⟨p.1.val % n, Nat.mod_lt p.1.val (NeZero.pos n)⟩,
        ⟨p.2.val % n, Nat.mod_lt p.2.val (NeZero.pos n)⟩) = (i₁, i₂)) ↔ p = (i₁, i₂) := by
    intro ⟨p₁, p₂⟩
    simp [Nat.mod_eq_of_lt p₁.isLt, Nat.mod_eq_of_lt p₂.isLt]
  simp [hmod]

variable (L) in
/-- The linear operator $f(X, Y) \mapsto f(X^{q^n} - X, Y)$ on $\mathscr{M}_{q, L}[X, Y]$
from Equation (2). -/
noncomputable def substXFrobSub (n : ℕ) : BilinearizedPoly L →ₗ[L] BilinearizedPoly L :=
  Finsupp.lsum L fun s : ℕ × ℕ ↦
    LinearMap.smulRight LinearMap.id
      (Finsupp.single (s.1 + n, s.2) (1 : L) - Finsupp.single s (1 : L))

@[simp] lemma substXFrobSub_single {n : ℕ} (s : ℕ × ℕ) (c : L) :
    substXFrobSub L n (Finsupp.single s c) =
      Finsupp.single (s.1 + n, s.2) c - Finsupp.single s c := by
  unfold substXFrobSub
  rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by ext; simp)]
  simp [smul_sub, Finsupp.smul_single]

variable (L) in
/-- The linear operator $g(X, Y) \mapsto g(X, Y^{q^n} - Y)$ on $\mathscr{M}_{q, L}[X, Y]$
from Equation (2). -/
noncomputable def substYFrobSub (n : ℕ) : BilinearizedPoly L →ₗ[L] BilinearizedPoly L :=
  Finsupp.lsum L fun s : ℕ × ℕ ↦
    LinearMap.smulRight LinearMap.id
      (Finsupp.single (s.1, s.2 + n) (1 : L) - Finsupp.single s (1 : L))

@[simp] lemma substYFrobSub_single {n : ℕ} (s : ℕ × ℕ) (c : L) :
    substYFrobSub L n (Finsupp.single s c) =
      Finsupp.single (s.1, s.2 + n) c - Finsupp.single s c := by
  unfold substYFrobSub
  rw [Finsupp.lsum_apply, Finsupp.sum_single_index (by ext; simp)]
  simp [smul_sub, Finsupp.smul_single]

variable (L) in
/-- Equation (2): The subspace
$U_{X, Y} = \{f(X^{q^n} - X, Y) + g(X, Y^{q^n} - Y) \mid f, g \in \mathscr{M}_{q, L}[X, Y]\}$ of
$\mathscr{M}_{q, L}[X, Y]$, equal to the kernel of modulo-$n$ exponent reduction. -/
noncomputable def subspaceUXY (n : ℕ) [NeZero n] : Submodule L (BilinearizedPoly L) :=
  LinearMap.ker (reduceBivarMod L n)

lemma subspaceUXY_def (n : ℕ) [NeZero n] :
    subspaceUXY L n = LinearMap.ker (reduceBivarMod L n) := rfl

/-- Every generator $X^{q^{t+n}} Y^{q^s} - X^{q^t} Y^{q^s}$ of $U_{X, Y}$ lies in
`subspaceUXY L n` (proof of Lemma 3.5, line 354). -/
theorem sub_shift_left_mem_subspaceUXY {n : ℕ} [NeZero n] (t s : ℕ) (c : L) :
    Finsupp.single (t + n, s) c - Finsupp.single (t, s) c ∈ subspaceUXY L n := by
  rw [subspaceUXY, LinearMap.mem_ker, map_sub, sub_eq_zero]
  ext p
  simp [Nat.add_mod_right]

/-- Every generator $X^{q^t} Y^{q^{s+n}} - X^{q^t} Y^{q^s}$ of $U_{X, Y}$ lies in
`subspaceUXY L n` (proof of Lemma 3.5, line 354). -/
theorem sub_shift_right_mem_subspaceUXY {n : ℕ} [NeZero n] (t s : ℕ) (c : L) :
    Finsupp.single (t, s + n) c - Finsupp.single (t, s) c ∈ subspaceUXY L n := by
  rw [subspaceUXY, LinearMap.mem_ker, map_sub, sub_eq_zero]
  ext p
  simp [Nat.add_mod_right]

private lemma single_shift_left_mem_range {n : ℕ} (a b k : ℕ) (c : L) :
    Finsupp.single (a + k * n, b) c - Finsupp.single (a, b) c ∈
      LinearMap.range (substXFrobSub L n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Finsupp.single (a + (k + 1) * n, b) c - Finsupp.single (a + k * n, b) c ∈
        LinearMap.range (substXFrobSub L n) := by
      refine ⟨Finsupp.single (a + k * n, b) c, ?_⟩
      rw [substXFrobSub_single, add_mul, one_mul, ← add_assoc]
    have heq : Finsupp.single (a + (k + 1) * n, b) c - Finsupp.single (a, b) c =
        (Finsupp.single (a + (k + 1) * n, b) c - Finsupp.single (a + k * n, b) c) +
          (Finsupp.single (a + k * n, b) c - Finsupp.single (a, b) c) := by
      abel
    rw [heq]
    exact Submodule.add_mem _ hstep ih

private lemma single_shift_right_mem_range {n : ℕ} (a b k : ℕ) (c : L) :
    Finsupp.single (a, b + k * n) c - Finsupp.single (a, b) c ∈
      LinearMap.range (substYFrobSub L n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Finsupp.single (a, b + (k + 1) * n) c - Finsupp.single (a, b + k * n) c ∈
        LinearMap.range (substYFrobSub L n) := by
      refine ⟨Finsupp.single (a, b + k * n) c, ?_⟩
      rw [substYFrobSub_single, add_mul, one_mul, ← add_assoc]
    have heq : Finsupp.single (a, b + (k + 1) * n) c - Finsupp.single (a, b) c =
        (Finsupp.single (a, b + (k + 1) * n) c - Finsupp.single (a, b + k * n) c) +
          (Finsupp.single (a, b + k * n) c - Finsupp.single (a, b) c) := by
      abel
    rw [heq]
    exact Submodule.add_mem _ hstep ih

/-- **Equation (2)**: The kernel of modulo-$n$ degree reduction coincides
with $\{f(X^{q^n} - X, Y) + g(X, Y^{q^n} - Y) \mid f, g \in \mathscr{M}_{q, L}[X, Y]\}$. -/
theorem subspaceUXY_eq_sup_range (n : ℕ) [NeZero n] :
    subspaceUXY L n =
      LinearMap.range (substXFrobSub L n) ⊔ LinearMap.range (substYFrobSub L n) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro P hP
    let R : BilinearizedPoly L :=
      ∑ s ∈ P.support, Finsupp.single (s.1 % n, s.2 % n) (P s)
    have hPR : P - R ∈
        LinearMap.range (substXFrobSub L n) ⊔ LinearMap.range (substYFrobSub L n) := by
      have hdiff : P - R =
          ∑ s ∈ P.support,
            (Finsupp.single s (P s) - Finsupp.single (s.1 % n, s.2 % n) (P s)) := by
        have hPsum : (∑ s ∈ P.support, Finsupp.single s (P s)) = P := Finsupp.sum_single P
        rw [Finset.sum_sub_distrib, hPsum]
      rw [hdiff]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      have hs1 : s.1 % n + (s.1 / n) * n = s.1 := by
        rw [mul_comm]; exact Nat.mod_add_div s.1 n
      have hs2 : s.2 % n + (s.2 / n) * n = s.2 := by
        rw [mul_comm]; exact Nat.mod_add_div s.2 n
      have hsplit : Finsupp.single s (P s) - Finsupp.single (s.1 % n, s.2 % n) (P s) =
          (Finsupp.single (s.1 % n + (s.1 / n) * n, s.2) (P s) -
            Finsupp.single (s.1 % n, s.2) (P s)) +
          (Finsupp.single (s.1 % n, s.2 % n + (s.2 / n) * n) (P s) -
            Finsupp.single (s.1 % n, s.2 % n) (P s)) := by
        rw [hs1, hs2, Prod.mk.eta]; abel
      rw [hsplit]
      exact Submodule.add_mem_sup (single_shift_left_mem_range (s.1 % n) s.2 (s.1 / n) (P s))
        (single_shift_right_mem_range (s.1 % n) (s.2 % n) (s.2 / n) (P s))
    have hredR : reduceBivarMod L n R = 0 := by
      rw [subspaceUXY_def, LinearMap.mem_ker] at hP
      rw [← hP]
      calc reduceBivarMod L n R
          = ∑ s ∈ P.support,
              reduceBivarMod L n (Finsupp.single (s.1 % n, s.2 % n) (P s)) := map_sum _ _ _
        _ = ∑ s ∈ P.support, reduceBivarMod L n (Finsupp.single s (P s)) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            ext p
            simp [Nat.mod_eq_of_lt (Nat.mod_lt s.1 (NeZero.pos n)),
              Nat.mod_eq_of_lt (Nat.mod_lt s.2 (NeZero.pos n))]
        _ = reduceBivarMod L n (∑ s ∈ P.support, Finsupp.single s (P s)) := (map_sum _ _ _).symm
        _ = reduceBivarMod L n P := by
            rw [show (∑ s ∈ P.support, Finsupp.single s (P s)) = P from Finsupp.sum_single P]
    have hsum_R_apply : ∀ a b : ℕ, R (a, b) =
        ∑ s ∈ P.support, Finsupp.single (s.1 % n, s.2 % n) (P s) (a, b) := fun a b ↦ by
      dsimp only [R]
      clear hPR hredR hP
      induction P.support using Finset.induction with
      | empty => simp
      | @insert s₀ S hs₀ ih =>
        rw [Finset.sum_insert hs₀, Finset.sum_insert hs₀, Finsupp.add_apply, ih]
    have hR0 : R = 0 := by
      ext ⟨a, b⟩
      by_cases ha : a < n
      · by_cases hb : b < n
        · have hR_eval : R (a, b) = reduceBivarMod L n R (⟨a, ha⟩, ⟨b, hb⟩) := by
            rw [hsum_R_apply a b]
            dsimp only [R]
            rw [map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [reduceBivarMod_single, Finsupp.single_apply]
            have hiff :
                ((⟨s.1 % n % n, Nat.mod_lt _ (NeZero.pos n)⟩,
                  ⟨s.2 % n % n, Nat.mod_lt _ (NeZero.pos n)⟩) =
                  ((⟨a, ha⟩ : Fin n), (⟨b, hb⟩ : Fin n))) ↔ (s.1 % n, s.2 % n) = (a, b) := by
              simp [Prod.ext_iff, Fin.ext_iff, Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos n))]
            exact ite_congr (propext hiff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
          rw [hR_eval, hredR]; rfl
        · rw [hsum_R_apply a b]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [Finsupp.single_apply]
          split_ifs with hEq
          · have hlt : s.2 % n < n := Nat.mod_lt s.2 (NeZero.pos n)
            rw [show s.2 % n = b from (Prod.ext_iff.mp hEq).2] at hlt
            exact (hb hlt).elim
          · rfl
      · rw [hsum_R_apply a b]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [Finsupp.single_apply]
        split_ifs with hEq
        · have hlt : s.1 % n < n := Nat.mod_lt s.1 (NeZero.pos n)
          rw [show s.1 % n = a from (Prod.ext_iff.mp hEq).1] at hlt
          exact (ha hlt).elim
        · rfl
    simpa [hR0] using hPR
  · rintro _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | single s c =>
      rw [substXFrobSub_single]
      exact sub_shift_left_mem_subspaceUXY s.1 s.2 c
  · rintro _ ⟨g, rfl⟩
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | single s c =>
      rw [substYFrobSub_single]
      exact sub_shift_right_mem_subspaceUXY s.1 s.2 c

variable (L) in
/-- Linear equivalence between the quotient space $\mathscr{M}_{q, L}[X, Y] / U_{X, Y}$ and
functions $\mathrm{Fin}\ n \times \mathrm{Fin}\ n \to L$. -/
noncomputable def quotUXYEquivFun (n : ℕ) [NeZero n] :
    (BilinearizedPoly L ⧸ subspaceUXY L n) ≃ₗ[L] (Fin n × Fin n → L) :=
  { (subspaceUXY L n).liftQ (reduceBivarMod L n) le_rfl with
    invFun := (subspaceUXY L n).mkQ.comp (embedReducedBivar L n)
    left_inv := fun q ↦ by
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      apply (Submodule.Quotient.eq (subspaceUXY L n)).mpr
      change embedReducedBivar L n (reduceBivarMod L n P) - P ∈
        LinearMap.ker (reduceBivarMod L n)
      rw [LinearMap.mem_ker, map_sub, reduceBivarMod_embedReducedBivar, sub_self]
    right_inv := fun g ↦ by
      change reduceBivarMod L n (embedReducedBivar L n g) = g
      exact reduceBivarMod_embedReducedBivar g }

@[simp] lemma quotUXYEquivFun_mk_single {n : ℕ} [NeZero n] (s : ℕ × ℕ) (c : L)
    (p : Fin n × Fin n) :
    quotUXYEquivFun L n (Submodule.Quotient.mk (Finsupp.single s c)) p =
      if (⟨s.1 % n, Nat.mod_lt s.1 (NeZero.pos n)⟩,
          ⟨s.2 % n, Nat.mod_lt s.2 (NeZero.pos n)⟩) = p then c else 0 := by
  change reduceBivarMod L n (Finsupp.single s c) p = _
  exact reduceBivarMod_single s c p

variable (L) in
/-- **Lemma 3.5**: The set
$\{\overline{X^{q^{i_1}} Y^{q^{i_2}}} : i \in \llbracket 0, n-1\rrbracket^2\}$ is an $L$-basis of
the quotient space $\mathscr{M}_{q, L}[X, Y] / U_{X, Y}$. -/
noncomputable def quotBasis (n : ℕ) [NeZero n] :
    Module.Basis (Fin n × Fin n) L (BilinearizedPoly L ⧸ subspaceUXY L n) :=
  (Pi.basisFun L (Fin n × Fin n)).map (quotUXYEquivFun L n).symm

@[simp] lemma quotBasis_apply {n : ℕ} [NeZero n] (i : Fin n × Fin n) :
    quotBasis L n i = Submodule.Quotient.mk (Finsupp.single (i.1.val, i.2.val) 1) := by
  apply (quotUXYEquivFun L n).injective
  ext p
  simp only [quotBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Pi.basisFun_apply, quotUXYEquivFun_mk_single, Pi.single_apply]
  have hmod :
      ((⟨i.1.val % n, Nat.mod_lt i.1.val (NeZero.pos n)⟩,
        ⟨i.2.val % n, Nat.mod_lt i.2.val (NeZero.pos n)⟩) = p) ↔ p = i := by
    rcases i with ⟨i₁, i₂⟩
    rcases p with ⟨p₁, p₂⟩
    simp [Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt, eq_comm]
  simp [hmod]

@[simp] lemma quotBasis_repr_apply {n : ℕ} [NeZero n]
    (q : BilinearizedPoly L ⧸ subspaceUXY L n) (i : Fin n × Fin n) :
    (quotBasis L n).repr q i = quotUXYEquivFun L n q i := rfl

/-- The reduced support $\mathrm{Supp}(\overline{f}) \subseteq \llbracket 0, n-1\rrbracket^2$ of an
element $\overline{f} \in \mathscr{M}_{q, L}[X, Y] / U_{X, Y}$ (Subsection 3.1, line 365). -/
noncomputable def quotSupp {n : ℕ} [NeZero n]
    (q : BilinearizedPoly L ⧸ subspaceUXY L n) : Finset (Fin n × Fin n) :=
  ((quotBasis L n).repr q).support

lemma quotSupp_def {n : ℕ} [NeZero n] (q : BilinearizedPoly L ⧸ subspaceUXY L n) :
    quotSupp q = ((quotBasis L n).repr q).support := rfl

@[simp, grind =] lemma mem_quotSupp {n : ℕ} [NeZero n]
    (q : BilinearizedPoly L ⧸ subspaceUXY L n) (i : Fin n × Fin n) :
    i ∈ quotSupp q ↔ quotUXYEquivFun L n q i ≠ 0 :=
  Finsupp.mem_support_iff

variable (L) in
/-- **Proposition 3.6**: The $L$-linear isomorphism
$I_1 : \mathscr{M}_{q, L}[X, Y] / U_{X, Y} \simeqₗ[L] L^{n \times n}$ sending
$\overline{X^{q^{i_1}} Y^{q^{i_2}}}$ to the elementary matrix $E_i$. -/
noncomputable def isoI1 (n : ℕ) [NeZero n] :
    (BilinearizedPoly L ⧸ subspaceUXY L n) ≃ₗ[L] Matrix (Fin n) (Fin n) L :=
  (quotUXYEquivFun L n).trans
    { toFun := fun g ↦ Matrix.of fun i₁ i₂ ↦ g (i₁, i₂)
      invFun := fun M p ↦ M p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] lemma isoI1_apply {n : ℕ} [NeZero n]
    (q : BilinearizedPoly L ⧸ subspaceUXY L n) (i₁ i₂ : Fin n) :
    isoI1 L n q i₁ i₂ = quotUXYEquivFun L n q (i₁, i₂) := rfl

@[simp] lemma isoI1_symm_apply {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) L) (i₁ i₂ : Fin n) :
    quotUXYEquivFun L n ((isoI1 L n).symm M) (i₁, i₂) = M i₁ i₂ := by
  change (quotUXYEquivFun L n) ((quotUXYEquivFun L n).symm (fun p ↦ M p.1 p.2)) (i₁, i₂) =
    M i₁ i₂
  rw [LinearEquiv.apply_symm_apply]

/-- On basis elements, $I_1(\overline{X^{q^{i_1}} Y^{q^{i_2}}}) = E_{(i_1, i_2)}$
(Proposition 3.6). -/
theorem isoI1_quotBasis {n : ℕ} [NeZero n] (i : Fin n × Fin n) :
    isoI1 L n (quotBasis L n i) = Matrix.single i.1 i.2 1 := by
  classical
  ext j₁ j₂
  rw [isoI1_apply, ← quotBasis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Matrix.single]
  simp [Prod.ext_iff, eq_comm]

/-- **Proposition 3.6**: The $L$-linear isomorphism
$I_2 : L^{n \times n} \simeqₗ[L] L^{n \times n}$ given by
$I_2(K) = M(\alpha)^\top K M(\alpha)$, with inverse
$M \mapsto M(\alpha^\perp) M M(\alpha^\perp)^\top$. -/
noncomputable def isoI2 {n : ℕ} (α : Module.Basis (Fin n) F L) :
    Matrix (Fin n) (Fin n) L ≃ₗ[L] Matrix (Fin n) (Fin n) L where
  toFun K := (mooreMatrix F α)ᵀ * K * mooreMatrix F α
  invFun M := mooreMatrix F (dualBasis α) * M * (mooreMatrix F (dualBasis α))ᵀ
  left_inv K := by
    calc mooreMatrix F (dualBasis α) * ((mooreMatrix F α)ᵀ * K * mooreMatrix F α) *
          (mooreMatrix F (dualBasis α))ᵀ
        = (mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ) * K *
            (mooreMatrix F α * (mooreMatrix F (dualBasis α))ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = K := by
          have h1 : mooreMatrix F (dualBasis α) * (mooreMatrix F α)ᵀ = 1 :=
            mul_eq_one_comm.mpr (transpose_mooreMatrix_mul_dualBasis α)
          rw [h1, mooreMatrix_mul_transpose_dualBasis α, Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    calc (mooreMatrix F α)ᵀ *
          (mooreMatrix F (dualBasis α) * M * (mooreMatrix F (dualBasis α))ᵀ) * mooreMatrix F α
        = ((mooreMatrix F α)ᵀ * mooreMatrix F (dualBasis α)) * M *
            ((mooreMatrix F (dualBasis α))ᵀ * mooreMatrix F α) := by
          simp only [Matrix.mul_assoc]
      _ = M := by
          rw [transpose_mooreMatrix_mul_dualBasis α, transpose_dualBasis_mul_mooreMatrix α,
            Matrix.one_mul, Matrix.mul_one]
  map_add' K₁ K₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c K := by simp

@[simp, grind =] lemma isoI2_apply {n : ℕ} (α : Module.Basis (Fin n) F L)
    (K : Matrix (Fin n) (Fin n) L) :
    isoI2 α K = (mooreMatrix F α)ᵀ * K * mooreMatrix F α := rfl

@[simp, grind =] lemma isoI2_symm_apply {n : ℕ} (α : Module.Basis (Fin n) F L)
    (M : Matrix (Fin n) (Fin n) L) :
    (isoI2 α).symm M = mooreMatrix F (dualBasis α) * M * (mooreMatrix F (dualBasis α))ᵀ := rfl

/-- Reduction of Frobenius powers $x^{q^m} = x^{q^{m \bmod n}}$ when $\dim_F L = n$. -/
lemma pow_card_pow_mod_eq {n : ℕ} (α : Module.Basis (Fin n) F L)
    (x : L) (m : ℕ) :
    x ^ (Fintype.card F ^ m) = x ^ (Fintype.card F ^ (m % n)) := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  have hfin : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  have h1 : ∀ z : L, z ^ (Fintype.card F ^ n) = z := fun z ↦ by
    rw [← hfin, pow_card_pow_finrank]
  have hdiv := (Nat.div_add_mod m n).symm
  conv_lhs => rw [hdiv]
  induction (m / n) with
  | zero => simp
  | succ k ih =>
    have hexp : n * (k + 1) + m % n = (n * k + m % n) + n := by ring
    rw [hexp, pow_add, pow_mul, h1, ih]

/-- Evaluation of a bilinearised $q$-polynomial at any pair $(\alpha_{i_1}, \alpha_{i_2})$ vanishes
on $U_{X, Y}$ because $\alpha_j^{q^n} = \alpha_j$ for all $\alpha_j \in L$. -/
theorem evalBilinear_eq_on_quotUXY {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (P : BilinearizedPoly L) (j₁ j₂ : Fin n) :
    evalBilinear F P (α j₁) (α j₂) =
      ((isoI1 L n).trans (isoI2 α)) (Submodule.Quotient.mk P) j₁ j₂ := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ =>
    rw [evalBilinear_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂,
      Submodule.Quotient.mk_add, map_add, Matrix.add_apply]
  | single s c =>
    rw [evalBilinear_single, pow_card_pow_mod_eq α (α j₁) s.1,
      pow_card_pow_mod_eq α (α j₂) s.2]
    let r₁ : Fin n := ⟨s.1 % n, Nat.mod_lt s.1 (NeZero.pos n)⟩
    let r₂ : Fin n := ⟨s.2 % n, Nat.mod_lt s.2 (NeZero.pos n)⟩
    simp only [LinearEquiv.trans_apply, isoI2_apply, Matrix.mul_apply, Matrix.transpose_apply,
      mooreMatrix_apply, isoI1_apply, quotUXYEquivFun_mk_single]
    have hsum :
        (∑ x : Fin n,
          (∑ y : Fin n,
            α j₁ ^ (Fintype.card F ^ y.val) *
              if (r₁, r₂) = (y, x) then c else 0) *
            α j₂ ^ (Fintype.card F ^ x.val)) =
          c * α j₁ ^ (Fintype.card F ^ r₁.val) * α j₂ ^ (Fintype.card F ^ r₂.val) := by
      rw [Finset.sum_eq_single r₂]
      · rw [Finset.sum_eq_single r₁]
        · simp only [↓reduceIte]; ring
        · intro y _ hy
          have hne : (r₁, r₂) ≠ (y, r₂) := fun h ↦ hy (Prod.ext_iff.mp h).1.symm
          simp [hne]
        · intro h; exact (h (Finset.mem_univ r₁)).elim
      · intro x _ hx
        convert zero_mul (α j₂ ^ (Fintype.card F ^ x.val))
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : (r₁, r₂) ≠ (y, x) := fun h ↦ hx (Prod.ext_iff.mp h).2.symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ r₂)).elim
    exact hsum.symm

/-- Evaluation of a bilinearised $q$-polynomial at all pairs $(\alpha_{i_1}, \alpha_{i_2})$ of an
$F$-basis $\alpha$ of $L$, as an $L$-linear map
$\mathscr{M}_{q, L}[X, Y] \toₗ[L] L^{n \times n}$. -/
noncomputable def evalBilinearMatrixMap {n : ℕ} (α : Module.Basis (Fin n) F L) :
    BilinearizedPoly L →ₗ[L] Matrix (Fin n) (Fin n) L where
  toFun P := Matrix.of fun i₁ i₂ ↦ evalBilinear F P (α i₁) (α i₂)
  map_add' P₁ P₂ := by
    ext i₁ i₂
    simp [evalBilinear_add]
  map_smul' c P := by
    ext i₁ i₂
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact evalBilinear_smul c P (α i₁) (α i₂)

@[simp] lemma evalBilinearMatrixMap_apply {n : ℕ} (α : Module.Basis (Fin n) F L)
    (P : BilinearizedPoly L) (i₁ i₂ : Fin n) :
    evalBilinearMatrixMap α P i₁ i₂ = evalBilinear F P (α i₁) (α i₂) := rfl

/-- Evaluation of a bilinearised $q$-polynomial at $(\alpha_{i_1}, \alpha_{i_2})$ vanishes on
$U_{X, Y}$ because $x^{q^n} = x$ for all $x \in L$ when $\dim_F L = n$. -/
theorem subspaceUXY_le_ker_evalBilinearMatrixMap {n : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) :
    subspaceUXY L n ≤ LinearMap.ker (evalBilinearMatrixMap α) := by
  rw [subspaceUXY_eq_sup_range, sup_le_iff]
  constructor
  · rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single s c =>
      rw [substXFrobSub_single, map_sub]
      ext i₁ i₂
      simp only [Matrix.sub_apply, Matrix.zero_apply, evalBilinearMatrixMap_apply,
        evalBilinear_single]
      have hpow : α i₁ ^ (Fintype.card F ^ (s.1 + n)) = α i₁ ^ (Fintype.card F ^ s.1) := by
        rw [pow_card_pow_mod_eq α (α i₁) (s.1 + n), Nat.add_mod_right,
          ← pow_card_pow_mod_eq α (α i₁) s.1]
      rw [hpow, sub_self]
  · rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | single s c =>
      rw [substYFrobSub_single, map_sub]
      ext i₁ i₂
      simp only [Matrix.sub_apply, Matrix.zero_apply, evalBilinearMatrixMap_apply,
        evalBilinear_single]
      have hpow : α i₂ ^ (Fintype.card F ^ (s.2 + n)) = α i₂ ^ (Fintype.card F ^ s.2) := by
        rw [pow_card_pow_mod_eq α (α i₂) (s.2 + n), Nat.add_mod_right,
          ← pow_card_pow_mod_eq α (α i₂) s.2]
      rw [hpow, sub_self]

/-- The descended evaluation $L$-linear map
$\mathscr{M}_{q, L}[X, Y] / U_{X, Y} \toₗ[L] L^{n \times n}$ induced by `evalBilinear`. -/
noncomputable def quotEvalMap {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    (BilinearizedPoly L ⧸ subspaceUXY L n) →ₗ[L] Matrix (Fin n) (Fin n) L :=
  (subspaceUXY L n).liftQ (evalBilinearMatrixMap α)
    (subspaceUXY_le_ker_evalBilinearMatrixMap α)

/-- Bijectivity of `quotEvalMap`, proved by showing it agrees pointwise with
$I_2 \circ I_1$. -/
theorem quotEvalMap_bijective {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    Function.Bijective (quotEvalMap α) := by
  have heq : quotEvalMap α = ((isoI1 L n).trans (isoI2 α)).toLinearMap := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    ext i₁ i₂
    change evalBilinear F P (α i₁) (α i₂) =
      ((isoI1 L n).trans (isoI2 α)) (Submodule.Quotient.mk P) i₁ i₂
    exact evalBilinear_eq_on_quotUXY α P i₁ i₂
  rw [heq]
  exact ((isoI1 L n).trans (isoI2 α)).bijective

/-- **Proposition 3.6**: The evaluation map
$\mathrm{ev} : \mathscr{M}_{q, L}[X, Y] / U_{X, Y} \simeqₗ[L] L^{n \times n}$ sending
$\overline{f(X, Y)} \mapsto (f(\alpha_{i_1}, \alpha_{i_2}))_{i \in \llbracket 1, n\rrbracket^2}$
is an isomorphism of $L$-linear spaces satisfying $\mathrm{ev} = I_2 \circ I_1$. -/
noncomputable def quotEvalEquiv {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    (BilinearizedPoly L ⧸ subspaceUXY L n) ≃ₗ[L] Matrix (Fin n) (Fin n) L :=
  LinearEquiv.ofBijective (quotEvalMap α) (quotEvalMap_bijective α)

/-- Factorisation identity $\mathrm{ev} = I_2 \circ I_1$ from Proposition 3.6. -/
theorem quotEvalEquiv_eq_comp {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L) :
    quotEvalEquiv α = (isoI1 L n).trans (isoI2 α) := by
  refine LinearEquiv.ext fun q ↦ ?_
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  ext i₁ i₂
  change evalBilinear F P (α i₁) (α i₂) =
    ((isoI1 L n).trans (isoI2 α)) (Submodule.Quotient.mk P) i₁ i₂
  exact evalBilinear_eq_on_quotUXY α P i₁ i₂

@[simp] theorem quotEvalEquiv_mk_apply {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (P : BilinearizedPoly L) (i₁ i₂ : Fin n) :
    quotEvalEquiv α (Submodule.Quotient.mk P) i₁ i₂ = evalBilinear F P (α i₁) (α i₂) :=
  rfl

end QuotientAndEvaluation

section Example3_7

/-- Example 3.7: The bilinearised $q$-polynomial
$f(X, Y) = a X^2 Y^4 + X Y^2 + a^2 X^2 Y$. -/
noncomputable def example3_7_poly {L : Type*} [Ring L] (a : L) : BilinearizedPoly L :=
  Finsupp.single (1, 2) a + Finsupp.single (0, 1) 1 + Finsupp.single (1, 0) (a ^ 2)

/-- Example 3.7: Verification of $I_1(\overline{f(X, Y)})$ for
$f(X, Y) = a X^2 Y^4 + X Y^2 + a^2 X^2 Y$ ($n = 3$). -/
theorem example3_7_I1 {L : Type*} [Field L] (a : L) :
    isoI1 L 3 (Submodule.Quotient.mk (example3_7_poly a)) =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 1 => 1
        | 1, 0 => a ^ 2
        | 1, 2 => a
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example3_7_poly, isoI1_apply, map_add, quotUXYEquivFun_mk_single]

lemma zmod2_charP {L : Type*} [Field L] [Algebra (ZMod 2) L] : CharP L 2 :=
  ⟨fun n ↦ by
    rw [← map_natCast (algebraMap (ZMod 2) L) n,
      map_eq_zero_iff (algebraMap (ZMod 2) L) (RingHom.injective _),
      ZMod.natCast_eq_zero_iff]⟩

lemma example3_7_powers_li {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (b : L) (hb : b ^ 3 = b + 1) :
    LinearIndependent (ZMod 2) ![1, b, b ^ 2] := by
  have : CharP L 2 := zmod2_charP
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  have hb0 : b ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by decide : 3 ≠ 0), zero_add] at hb
    exact zero_ne_one hb
  have hb1 : b ≠ 1 := fun h ↦ by
    rw [h, one_pow] at hb
    exact one_ne_zero (by linear_combination -hb : (1 : L) = 0)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc' : c 0 • (1 : L) + c 1 • b + c 2 • b ^ 2 = 0 := by
    simpa [Fin.sum_univ_three] using hc
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 (c 0) with h0 | h0 <;> rcases hz2 (c 1) with h1 | h1 <;>
    rcases hz2 (c 2) with h2c | h2c
  · fin_cases i <;> simp [h0, h1, h2c]
  · exfalso
    rw [h0, h1, h2c] at hc'
    simp only [zero_smul, one_smul, zero_add] at hc'
    exact hb0 (sq_eq_zero_iff.mp hc')
  · exfalso
    rw [h0, h1, h2c] at hc'
    simp only [zero_smul, one_smul, zero_add, add_zero] at hc'
    exact hb0 hc'
  · exfalso
    rw [h0, h1, h2c] at hc'
    simp only [zero_smul, one_smul, zero_add] at hc'
    have hmul : b * (b + 1) = 0 := by linear_combination hc'
    rcases mul_eq_zero.mp hmul with h | h
    · exact hb0 h
    · exact hb1 (by linear_combination h - h2 : b = 1)
  · exfalso
    rw [h0, h1, h2c] at hc'
    simp only [zero_smul, one_smul, add_zero] at hc'
    exact one_ne_zero hc'
  · exfalso
    rw [h0, h1, h2c] at hc'
    simp only [zero_smul, one_smul, add_zero] at hc'
    have hb3 : b ^ 3 = b := by linear_combination b * hc' - b * h2
    exact one_ne_zero (by linear_combination hb3 - hb : (1 : L) = 0)
  · exfalso
    rw [h0, h1, h2c] at hc'
    simp only [zero_smul, one_smul, add_zero] at hc'
    exact hb1 (by linear_combination hc' - h2 : b = 1)
  · exfalso
    rw [h0, h1, h2c] at hc'
    simp only [one_smul] at hc'
    have hb3 : b ^ 3 + 1 = 0 := by linear_combination (b - 1) * hc' + h2
    exact hb0 (by linear_combination hb3 - hb - h2 : b = 0)

/-- Example 3.7: If $\dim_{\mathbb{F}_2} L = 3$ and $b \in L$ satisfies $b^3 = b + 1$, then
$(a, a^2, a^4)$ with $a = b^3$ is a normal $\mathbb{F}_2$-basis of $L$. -/
noncomputable def example3_7_normalBasis {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (hdim : Module.finrank (ZMod 2) L = 3) (b : L) (hb : b ^ 3 = b + 1) :
    Module.Basis (Fin 3) (ZMod 2) L := by
  let a := b ^ 3
  let v : Fin 3 → L := ![a, a ^ 2, a ^ 4]
  have hv_li : LinearIndependent (ZMod 2) v := by
    have : CharP L 2 := zmod2_charP
    have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    have ha1 : a = b + 1 := hb
    have ha2 : a ^ 2 = b ^ 2 + 1 := by
      rw [ha1]
      linear_combination b * h2
    have ha4 : a ^ 4 = b ^ 2 + b + 1 := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]
      linear_combination b * hb + b ^ 2 * h2
    have hd' : d 0 • a + d 1 • a ^ 2 + d 2 • a ^ 4 = 0 := by
      simpa [Fin.sum_univ_three, v] using hd
    rw [ha4, ha2, ha1] at hd'
    have hcomb : (d 0 + d 1 + d 2) • (1 : L) + (d 0 + d 2) • b + (d 1 + d 2) • b ^ 2 = 0 := by
      simp only [Algebra.smul_def, map_add] at hd' ⊢
      linear_combination hd'
    have hli := (Fintype.linearIndependent_iff.mp (example3_7_powers_li b hb))
      ![d 0 + d 1 + d 2, d 0 + d 2, d 1 + d 2]
      (by simpa [Fin.sum_univ_three] using hcomb)
    have h0 : d 0 + d 1 + d 2 = 0 := by simpa using hli 0
    have h1 : d 0 + d 2 = 0 := by simpa using hli 1
    have h2' : d 1 + d 2 = 0 := by simpa using hli 2
    have hd1 : d 1 = 0 := by linear_combination h0 - h1
    have hd2 : d 2 = 0 := by linear_combination h2' - hd1
    have hd0 : d 0 = 0 := by linear_combination h1 - hd2
    fin_cases i <;> assumption
  exact basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, hdim])

@[simp] lemma example3_7_normalBasis_apply {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (hdim : Module.finrank (ZMod 2) L = 3) (b : L) (hb : b ^ 3 = b + 1) :
    (example3_7_normalBasis hdim b hb 0 = b ^ 3) ∧
      (example3_7_normalBasis hdim b hb 1 = (b ^ 3) ^ 2) ∧
      (example3_7_normalBasis hdim b hb 2 = (b ^ 3) ^ 4) := by
  simp [example3_7_normalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Example 3.7: Exact evaluation matrix $\mathrm{ev}(\overline{f(X, Y)})$ for
$f(X, Y) = a X^2 Y^4 + X Y^2 + a^2 X^2 Y$ over $\mathbb{F}_8 = \mathbb{F}_2(b)$ with
$b^3 = b + 1$, $a = b^3$, and $\alpha = (a, a^2, a^4)$. -/
theorem example3_7_ev {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (hdim : Module.finrank (ZMod 2) L = 3) (b : L) (hb : b ^ 3 = b + 1) :
    quotEvalEquiv (example3_7_normalBasis hdim b hb)
        (Submodule.Quotient.mk (example3_7_poly (b ^ 3))) =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => b ^ 5
        | 0, 1 => b ^ 3
        | 0, 2 => b ^ 2
        | 1, 0 => b ^ 3
        | 1, 1 => b ^ 3
        | 1, 2 => 1
        | 2, 0 => b ^ 5
        | 2, 1 => b ^ 6
        | _, _ => b ^ 2 := by
  have : CharP L 2 := zmod2_charP
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  have h3 : (3 : L) = 1 := by linear_combination h2
  have hb4 : b ^ 4 = b ^ 2 + b := by linear_combination b * hb
  have hb5 : b ^ 5 = b ^ 2 + b + 1 := by linear_combination b * hb4 + hb
  have hb6 : b ^ 6 = b ^ 2 + 1 := by linear_combination b * hb5 + hb + b * h2
  have hb7 : b ^ 7 = 1 := by linear_combination b * hb6 + hb + b * h2
  have hpow7 : ∀ k : ℕ, b ^ k = b ^ (k % 7) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, hb7, one_pow, one_mul]
  have hred : ∀ A B C : ℕ,
      b ^ A + b ^ B + b ^ C = b ^ (A % 7) + b ^ (B % 7) + b ^ (C % 7) := fun A B C ↦ by
    rw [hpow7 A, hpow7 B, hpow7 C]
  obtain ⟨hα0, hα1, hα2⟩ := example3_7_normalBasis_apply hdim b hb
  have hα : ∀ k : Fin 3, example3_7_normalBasis hdim b hb k = b ^ (3 * 2 ^ k.1) := fun k ↦ by
    fin_cases k
    · exact hα0
    · change example3_7_normalBasis hdim b hb 1 = b ^ (3 * 2 ^ 1)
      rw [hα1, ← pow_mul]; norm_num
    · change example3_7_normalBasis hdim b hb 2 = b ^ (3 * 2 ^ 2)
      rw [hα2, ← pow_mul]; norm_num
  have hsum : ∀ x y : L,
      evalBilinear (ZMod 2) (example3_7_poly (b ^ 3)) x y =
        b ^ 3 * x ^ 2 * y ^ 4 + x * y ^ 2 + (b ^ 3) ^ 2 * x ^ 2 * y := fun x y ↦ by
    rw [example3_7_poly, evalBilinear_add, evalBilinear_add, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      evalBilinear_single, evalBilinear_single, evalBilinear_single]
    simp only [ZMod.card]
    ring
  ext i j
  rw [quotEvalEquiv_mk_apply, hsum, hα i, hα j]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, ← pow_mul, ← pow_add, mul_assoc] <;>
    (conv_lhs => rw [hred]; norm_num) <;>
    (try simp only [hb, hb4, hb5, hb6]) <;>
    ring_nf <;>
    simp [h2, h3]

/-- **Counterexample to the printed evaluation matrix in Example 3.7** (see
`## Formalization Notes` in `Papers/arxiv_2604_16105/README.md`):
For $b^3 = b + 1$, $a = b^3$, and $\alpha = (a, a^2, a^4)$, **every** entry of the true evaluation
matrix $\mathrm{ev}(\overline{f(X, Y)})$ (`example3_7_ev`) differs from the printed matrix in
Example 3.7 (Subsection 3.1, lines 401–405). -/
theorem example3_7_ev_counterexample {L : Type*} [Field L] [Algebra (ZMod 2) L]
    (hdim : Module.finrank (ZMod 2) L = 3) (b : L) (hb : b ^ 3 = b + 1) :
    let printed : Matrix (Fin 3) (Fin 3) L :=
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => b ^ 4
        | 0, 1 => b ^ 5
        | 0, 2 => 1
        | 1, 0 => b ^ 4
        | 1, 1 => 1
        | 1, 2 => b ^ 4
        | 2, 0 => 1
        | 2, 1 => 0
        | _, _ => b ^ 5
    ∀ i j : Fin 3,
      quotEvalEquiv (example3_7_normalBasis hdim b hb)
          (Submodule.Quotient.mk (example3_7_poly (b ^ 3))) i j ≠ printed i j := by
  have : CharP L 2 := zmod2_charP
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  have hb4 : b ^ 4 = b ^ 2 + b := by linear_combination b * hb
  have hb5 : b ^ 5 = b ^ 2 + b + 1 := by linear_combination b * hb4 + hb
  have hb6 : b ^ 6 = b ^ 2 + 1 := by linear_combination b * hb5 + hb + b * h2
  have hli := Fintype.linearIndependent_iff.mp (example3_7_powers_li b hb)
  have hcomb : ∀ c₀ c₁ c₂ : ZMod 2,
      (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) ↔ c₀ • (1 : L) + c₁ • b + c₂ • b ^ 2 = 0 := by
    intro c₀ c₁ c₂
    refine ⟨fun ⟨h0, h1, h2'⟩ ↦ by simp [h0, h1, h2'], fun hsum ↦ ?_⟩
    have hz : ∑ k : Fin 3, ![c₀, c₁, c₂] k • ![1, b, b ^ 2] k = 0 := by
      simpa [Fin.sum_univ_three] using hsum
    have hres := hli ![c₀, c₁, c₂] hz
    exact ⟨by simpa using hres 0, by simpa using hres 1, by simpa using hres 2⟩
  have hev := example3_7_ev hdim b hb
  intro printed i j hEq
  rw [hev] at hEq
  have hdiff :
      (Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => b ^ 5
        | 0, 1 => b ^ 3
        | 0, 2 => b ^ 2
        | 1, 0 => b ^ 3
        | 1, 1 => b ^ 3
        | 1, 2 => 1
        | 2, 0 => b ^ 5
        | 2, 1 => b ^ 6
        | _, _ => b ^ 2) i j + printed i j = 0 := by
    rw [← CharTwo.sub_eq_add, sub_eq_zero]
    exact hEq
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, printed, hb, hb4, hb5, hb6] at hdiff
  · have hsum : (1 : ZMod 2) • (1 : L) + (0 : ZMod 2) • b + (0 : ZMod 2) • b ^ 2 = 0 := by
      simp only [zero_smul, one_smul, add_zero]; linear_combination hdiff - (b ^ 2 + b) * h2
    exact one_ne_zero ((hcomb 1 0 0).mpr hsum).1
  · have hsum : (0 : ZMod 2) • (1 : L) + (0 : ZMod 2) • b + (1 : ZMod 2) • b ^ 2 = 0 := by
      simp only [zero_smul, one_smul, zero_add]; linear_combination hdiff - (b + 1) * h2
    exact one_ne_zero ((hcomb 0 0 1).mpr hsum).2.2
  · have hsum : (1 : ZMod 2) • (1 : L) + (0 : ZMod 2) • b + (1 : ZMod 2) • b ^ 2 = 0 := by
      simp only [zero_smul, one_smul, add_zero]; linear_combination hdiff
    exact one_ne_zero ((hcomb 1 0 1).mpr hsum).1
  · have hsum : (1 : ZMod 2) • (1 : L) + (0 : ZMod 2) • b + (1 : ZMod 2) • b ^ 2 = 0 := by
      simp only [zero_smul, one_smul, add_zero]; linear_combination hdiff - b * h2
    exact one_ne_zero ((hcomb 1 0 1).mpr hsum).1
  · have hsum : (0 : ZMod 2) • (1 : L) + (1 : ZMod 2) • b + (0 : ZMod 2) • b ^ 2 = 0 := by
      simp only [zero_smul, one_smul, zero_add, add_zero]; linear_combination hdiff - h2
    exact one_ne_zero ((hcomb 0 1 0).mpr hsum).2.1
  · have hsum : (1 : ZMod 2) • (1 : L) + (1 : ZMod 2) • b + (1 : ZMod 2) • b ^ 2 = 0 := by
      simp only [one_smul]; linear_combination hdiff
    exact one_ne_zero ((hcomb 1 1 1).mpr hsum).1
  · have hsum : (0 : ZMod 2) • (1 : L) + (1 : ZMod 2) • b + (1 : ZMod 2) • b ^ 2 = 0 := by
      simp only [zero_smul, one_smul, zero_add]; linear_combination hdiff - h2
    exact one_ne_zero ((hcomb 0 1 1).mpr hsum).2.1
  · have hsum : (1 : ZMod 2) • (1 : L) + (0 : ZMod 2) • b + (1 : ZMod 2) • b ^ 2 = 0 := by
      simp only [zero_smul, one_smul, add_zero]; linear_combination hdiff
    exact one_ne_zero ((hcomb 1 0 1).mpr hsum).1
  · have hsum : (1 : ZMod 2) • (1 : L) + (1 : ZMod 2) • b + (0 : ZMod 2) • b ^ 2 = 0 := by
      simp only [zero_smul, one_smul, add_zero]; linear_combination hdiff - b ^ 2 * h2
    exact one_ne_zero ((hcomb 1 1 0).mpr hsum).1

/-- Non-vacuity witness for Example 3.7: there exists a field $L$ extending $\mathbb{F}_2$ of
degree $3$ containing a root $b$ of $X^3 + X + 1 = 0$ (i.e. $b^3 = b + 1$). -/
theorem exists_field_example3_7 :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (ZMod 2) L),
      Module.finrank (ZMod 2) L = 3 ∧ ∃ b : L, b ^ 3 = b + 1 := by
  let p : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  have hp_deg : p.natDegree = 3 := by
    have h1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree <
        (Polynomial.X ^ 3 : Polynomial (ZMod 2)).natDegree := by
      have hX3 : (Polynomial.X ^ 3 : Polynomial (ZMod 2)).natDegree = 3 :=
        Polynomial.natDegree_X_pow 3
      have hX1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree ≤ 1 :=
        Polynomial.natDegree_add_le _ _ |>.trans (by simp)
      omega
    rw [show p = Polynomial.X ^ 3 + (Polynomial.X + 1) from by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hp_irr : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hp_deg]; decide) ?_
    intro x
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  have : Fact (Irreducible p) := ⟨hp_irr⟩
  refine ⟨AdjoinRoot p, inferInstance, inferInstance, ?_, AdjoinRoot.root p, ?_⟩
  · simpa [hp_deg] using (AdjoinRoot.powerBasis hp_irr.ne_zero).finrank
  · have hroot : AdjoinRoot.root p ^ 3 + AdjoinRoot.root p + 1 = 0 := by
      simpa [p] using AdjoinRoot.eval₂_root p
    have h2 : (2 : AdjoinRoot p) = 0 := by
      have : CharP (AdjoinRoot p) 2 := zmod2_charP
      exact CharTwo.two_eq_zero
    linear_combination hroot - (AdjoinRoot.root p + 1) * h2

end Example3_7

end Papers.arxiv_2604_16105
