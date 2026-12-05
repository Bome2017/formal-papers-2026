module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, "Permutation polynomials from the trace functions", arXiv:2608.10776v1,
   https://arxiv.org/abs/2608.10776v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Finite.Trace

import TauCeti.FieldTheory.Finite.PowerSums

/-!
# Relative Trace Polynomials, Compositional Inverses, and Finite-Field Trace Helpers

This module establishes the foundational polynomial and trace identities over finite field
extensions $L / K$ used throughout the formalization of *Permutation polynomials from the trace
functions* (`arXiv:2608.10776`, Sections 2–4):

1. **Relative trace polynomial (`relTracePoly`)**: for a finite field extension $L / K$ with
   $q = |K|$ and $n = [L : K]$, `relTracePoly K L H` is the polynomial
   $\sum_{i < n} H^{q^i} \in L[X]$, whose evaluation at any $x \in L$ coincides identically with
   $\mathrm{algebraMap}_{K \to L}(\mathrm{Tr}_{L/K}(H(x)))$.
2. **Compositional inverse relation (`IsCompInverseMod`)**: bundles pointwise mutual inverses on a
   finite field $E$ together with the polynomial congruence
   $g(f(X)) \equiv f(g(X)) \equiv X \pmod{X^{|E|} - X}$ (`PPs_Trace.tex`, Section 1, lines
   147–148).
3. **Characteristic-two trace and quadratic-extension lemmas**: linearity and Frobenius-invariance
   of `relTracePoly`, the Artin–Schreier / quadratic-extension root existence criterion
   ($X^2 + t X + N = 0$ splits in $E / K$ when $[E : K] = 2$ and has no root in $K$ when
   $\mathrm{Tr}_{K / \mathbb{F}_2}(N / t^2) = 1$), and exact power-sum identities over
   $\mathbb{F}_{2^m}$ for odd $m$.

## Main declarations

* `Papers.«arxiv-2608.10776».relTracePoly`: the univariate relative trace polynomial
  $\sum_{i < [L : K]} H^{|K|^i} \in L[X]$.
* `Papers.«arxiv-2608.10776».eval_relTracePoly`: evaluation identity
  `(relTracePoly K L H).eval x = algebraMap K L (Algebra.trace K L (H.eval x))`.
* `Papers.«arxiv-2608.10776».IsCompInverseMod`: compositional inverse predicate modulo $X^{|E|} - X$
  and pointwise on $E$.
* `Papers.«arxiv-2608.10776».exists_root_quadratic_in_quadratic_ext`: existence of a root in a
  quadratic extension $E / K$ for any monic quadratic $X^2 + t X + N \in K[X]$, and irrationality
  over $K$ in characteristic $2$ when $\mathrm{Tr}_{K/\mathbb{F}_2}(N / t^2) = 1$.
* `Papers.«arxiv-2608.10776».sum_inv_trace_eq_one_self`: exact power-sum identity
  $\sum_{v \in \mathbb{F}_{2^m}^\times,\, \mathrm{Tr}(v^{-1}) = 1} v = 1$ for odd $m$.
* `Papers.«arxiv-2608.10776».trace_pow_natCard_sub_self`, `trace_algebraMap_eq`, and
  `trace_surjective_fin`: Frobenius invariance, scalar trace, and surjectivity of
  $\mathrm{Tr}_{L/K}$ over finite fields.

## Source correspondence

* `PPs_Trace.tex`, Section 1 (lines 147–148) and Section 2 (lines
  182–191): compositional inverse modulo $X^q - X$ and basic properties of $\mathrm{Tr}_q^{q^n}$.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2608_10776

section RelTracePoly

variable (K L : Type*) [Field K] [Finite K] [Field L] [Finite L] [Algebra K L]

/-- The univariate polynomial $\sum_{i < [L : K]} H^{|K|^i} \in L[X]$ representing the relative
trace $\mathrm{Tr}_{L/K}(H(X))$ embedded into $L[X]$. -/
noncomputable def relTracePoly (H : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (Module.finrank K L), H ^ (Nat.card K ^ i)

omit [Finite K] [Finite L] in
/-- Definitional unfolding of `relTracePoly`. -/
theorem relTracePoly_def (H : L[X]) :
    relTracePoly K L H = ∑ i ∈ Finset.range (Module.finrank K L), H ^ (Nat.card K ^ i) :=
  rfl

omit [Finite K] in
/-- Evaluating `relTracePoly K L H` at $x \in L$ equals
$\mathrm{algebraMap}_{K \to L}(\mathrm{Tr}_{L/K}(H(x)))$. -/
@[simp]
theorem eval_relTracePoly (H : L[X]) (x : L) :
    (relTracePoly K L H).eval x = algebraMap K L (Algebra.trace K L (H.eval x)) := by
  change (Polynomial.evalRingHom x) (relTracePoly K L H) = _
  rw [relTracePoly, map_sum]
  simp [← FiniteField.algebraMap_trace_eq_sum_pow]

omit [Finite K] in
/-- Relative trace polynomial of $X$ evaluates to
$\mathrm{algebraMap}_{K \to L}(\mathrm{Tr}_{L/K}(x))$. -/
theorem eval_relTracePoly_X (x : L) :
    (relTracePoly K L X).eval x = algebraMap K L (Algebra.trace K L x) := by
  simp

omit [Finite K] in
/-- Pointwise additivity of `relTracePoly`. -/
theorem eval_relTracePoly_add (H₁ H₂ : L[X]) (x : L) :
    (relTracePoly K L (H₁ + H₂)).eval x =
      (relTracePoly K L H₁).eval x + (relTracePoly K L H₂).eval x := by
  simp [map_add]

omit [Finite K] in
/-- Pointwise $K$-scalar homogeneity of `relTracePoly`. -/
theorem eval_relTracePoly_C_algebraMap_mul (c : K) (H : L[X]) (x : L) :
    (relTracePoly K L (C (algebraMap K L c) * H)).eval x =
      algebraMap K L c * (relTracePoly K L H).eval x := by
  rw [eval_relTracePoly, eval_mul, eval_C, ← Algebra.smul_def, map_smul,
    smul_eq_mul, map_mul (algebraMap K L), eval_relTracePoly]

omit [Finite K] in
/-- Frobenius invariance of `relTracePoly` on values:
$\mathrm{Tr}_{L/K}(y^{|K|}) = \mathrm{Tr}_{L/K}(y)$. -/
theorem trace_pow_natCard (y : L) :
    Algebra.trace K L (y ^ Nat.card K) = Algebra.trace K L y := by
  apply FaithfulSMul.algebraMap_injective K L
  rw [FiniteField.algebraMap_trace_eq_sum_pow K L (y ^ Nat.card K),
    FiniteField.algebraMap_trace_eq_sum_pow K L y]
  have hpow : ∀ i : ℕ, (y ^ Nat.card K) ^ (Nat.card K ^ i) = y ^ (Nat.card K ^ (i + 1)) :=
    fun i ↦ by rw [← pow_mul, pow_succ']
  simp_rw [hpow]
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hcard : Nat.card L = Nat.card K ^ k.succ := by
    rw [← hk]
    exact Module.natCard_eq_pow_finrank (K := K) (V := L)
  have hyL : y ^ Nat.card L = y := by
    let _ := Fintype.ofFinite L
    simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card y
  rw [hk, Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, pow_one, ← hcard, hyL, add_comm]

omit [Finite K] in
/-- Trace of $y^{|K|} - y$ vanishes for every $y \in L$. -/
theorem trace_pow_natCard_sub_self (y : L) :
    Algebra.trace K L (y ^ Nat.card K - y) = 0 := by
  rw [map_sub, trace_pow_natCard K L y, sub_self]

omit [Finite L] in
/-- Any element $c \in K$ lies in the Frobenius-fixed locus $x^{|K|} = x$ of $L$. -/
theorem algebraMap_pow_natCard (c : K) :
    (algebraMap K L c) ^ Nat.card K = algebraMap K L c := by
  rw [← map_pow]
  congr 1
  let _ := Fintype.ofFinite K
  simpa [Nat.card_eq_fintype_card] using FiniteField.pow_card c

omit [Finite L] in
/-- Every element in the range of `algebraMap K L` is fixed by the $|K|$-th power map. -/
theorem mem_range_algebraMap_iff_pow_natCard_eq {x : L} :
    x ∈ Set.range (algebraMap K L) ↔ x ^ Nat.card K = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    exact algebraMap_pow_natCard K L c
  · intro hx
    have h1 : x ∈ IntermediateField.frobeniusPow K L 1 := by
      rw [IntermediateField.mem_frobeniusPow, pow_one]
      exact hx
    rw [IntermediateField.frobeniusPow_one] at h1
    exact h1

omit [Finite K] [Finite L] in
/-- Trace of `algebraMap K L c` equals `Module.finrank K L • c`. -/
theorem trace_algebraMap_eq (c : K) :
    Algebra.trace K L (algebraMap K L c) = Module.finrank K L • c :=
  Algebra.trace_algebraMap c

omit [Finite K] in
/-- Surjectivity of `Algebra.trace K L` for finite fields. -/
theorem trace_surjective_fin : Function.Surjective (Algebra.trace K L) :=
  FiniteField.trace_surjective (K := K) (L := L)

end RelTracePoly

section CompInverse

variable (E : Type*) [Field E] [Finite E]

/-- $g \in E[X]$ is the compositional inverse of $f \in E[X]$ over the finite field $E$ if
$g(f(x)) = x$ and $f(g(x)) = x$ for all $x \in E$, equivalently
$g \circ f \equiv f \circ g \equiv X \pmod{X^{|E|} - X}$. -/
def IsCompInverseMod (f g : E[X]) : Prop :=
  (∀ x : E, g.eval (f.eval x) = x) ∧
  (∀ x : E, f.eval (g.eval x) = x) ∧
  (g.comp f) %ₘ (X ^ Nat.card E - X) = X %ₘ (X ^ Nat.card E - X) ∧
  (f.comp g) %ₘ (X ^ Nat.card E - X) = X %ₘ (X ^ Nat.card E - X)

/-- Construct `IsCompInverseMod E f g` from pointwise left-inverse `∀ x, g.eval (f.eval x) = x`
over a finite field $E$. -/
theorem isCompInverseMod_of_left_inv {f g : E[X]}
    (hl : ∀ x : E, g.eval (f.eval x) = x) :
    IsCompInverseMod E f g := by
  let _ := Fintype.ofFinite E
  have hinj : Function.Injective (fun x : E ↦ f.eval x) := fun x₁ x₂ hx ↦ by
    have hx' : f.eval x₁ = f.eval x₂ := hx
    rw [← hl x₁, hx', hl x₂]
  have hbij : Function.Bijective (fun x : E ↦ f.eval x) :=
    Finite.injective_iff_bijective.mp hinj
  have hr : ∀ y : E, f.eval (g.eval y) = y := fun y ↦ by
    obtain ⟨x, rfl⟩ := hbij.2 y
    rw [hl x]
  have hmod1 : (g.comp f) %ₘ (X ^ Nat.card E - X) = X %ₘ (X ^ Nat.card E - X) := by
    rw [Nat.card_eq_fintype_card, ← FiniteField.eval_eq_iff_modByMonic_eq]
    intro x
    simp [eval_comp, hl x]
  have hmod2 : (f.comp g) %ₘ (X ^ Nat.card E - X) = X %ₘ (X ^ Nat.card E - X) := by
    rw [Nat.card_eq_fintype_card, ← FiniteField.eval_eq_iff_modByMonic_eq]
    intro x
    simp [eval_comp, hr x]
  exact ⟨hl, hr, hmod1, hmod2⟩

omit [Finite E] in
/-- If `IsCompInverseMod E f g`, then `f` is a permutation polynomial over $E$. -/
theorem IsCompInverseMod.isPermutation_left {f g : E[X]} (h : IsCompInverseMod E f g) :
    f.IsPermutation :=
  Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ g.eval x, h.1, h.2.1⟩

omit [Finite E] in
/-- If `IsCompInverseMod E f g`, then `g` is a permutation polynomial over $E$. -/
theorem IsCompInverseMod.isPermutation_right {f g : E[X]} (h : IsCompInverseMod E f g) :
    g.IsPermutation :=
  Function.bijective_iff_has_inverse.mpr ⟨fun x ↦ f.eval x, h.2.1, h.1⟩

end CompInverse

section QuadraticAndCharTwo

/-- Every monic quadratic polynomial $X^2 + t X + N \in K[X]$ over a finite field $K$ has a root
in any quadratic extension $E / K$ (`Module.finrank K E = 2`). -/
theorem exists_root_quadratic_in_quadratic_ext
    (K E : Type*) [Field K] [Finite K] [Field E] [Finite E] [Algebra K E]
    (hdeg : Module.finrank K E = 2) (t N : K) :
    ∃ a : E, a ^ 2 + algebraMap K E t * a + algebraMap K E N = 0 := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite E
  let p := ringChar K
  have hp : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hcardE : Fintype.card E = Nat.card K ^ 2 := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := E), hdeg]
  let f : K[X] := X ^ 2 + C t * X + C N
  have hrew : f = X ^ 2 - (- C t * X - C N) := by
    change X ^ 2 + C t * X + C N = X ^ 2 - (- C t * X - C N)
    ring
  have hlt : (- C t * X - C N : K[X]).degree < (X ^ 2 : K[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [← map_neg]
      exact (degree_C_mul_X_le (-t)).trans_lt (by decide : (1 : WithBot ℕ) < 2)
    · exact degree_C_le.trans_lt (by decide : (0 : WithBot ℕ) < 2)
  have hf_monic : f.Monic := hrew ▸ (monic_X_pow 2).sub_of_left hlt
  have hf_natDeg : f.natDegree = 2 := by
    have hd : f.degree = 2 := by
      rw [hrew, degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
      rfl
    exact natDegree_eq_of_degree_eq_some hd
  by_cases hirr : Irreducible f
  · have hdvd : f ∣ X ^ Fintype.card E - X := by
      rw [hcardE]
      exact hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [hf_natDeg])
    have hsplits : (f.map (algebraMap K E)).Splits := by
      have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
      let _ : Algebra (ZMod p) E := ZMod.algebra E p
      have hspZ : ((X ^ Fintype.card E - X : (ZMod p)[X]).map (algebraMap (ZMod p) E)).Splits :=
        IsSplittingField.splits E (X ^ Fintype.card E - X : (ZMod p)[X])
      have hspE : (X ^ Fintype.card E - X : E[X]).Splits := by
        simpa [map_sub, map_pow, map_X] using hspZ
      have hdvdE : (f.map (algebraMap K E)) ∣ (X ^ Fintype.card E - X : E[X]) := by
        simpa using Polynomial.map_dvd (algebraMap K E) hdvd
      exact hspE.of_dvd (X_pow_sub_X_ne_zero Fintype.one_lt_card) hdvdE
    obtain ⟨a, ha⟩ := hsplits.exists_eval_eq_zero (by
      rw [degree_map_eq_of_injective (algebraMap K E).injective,
        degree_eq_natDegree hf_monic.ne_zero, hf_natDeg]
      decide)
    refine ⟨a, ?_⟩
    simpa [f] using ha
  · obtain ⟨g, hgi, hgdvd⟩ := exists_irreducible_of_natDegree_pos
      (by rw [hf_natDeg]; positivity : 0 < f.natDegree)
    have hg_le : g.natDegree ≤ 2 := hf_natDeg ▸ natDegree_le_of_dvd hgdvd hf_monic.ne_zero
    have hg_pos : 0 < g.natDegree := hgi.natDegree_pos
    have hg_ne2 : g.natDegree ≠ 2 := fun hg2 ↦
      hirr ((associated_of_dvd_of_natDegree_le hgdvd hf_monic.ne_zero (by omega)).irreducible hgi)
    have hg1 : g.natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hg1)
    have hfr : f.eval r = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hgdvd hr
    refine ⟨algebraMap K E r, ?_⟩
    have := congrArg (algebraMap K E) hfr
    simpa [f] using this

/-- Over a finite field $K$ of characteristic $2$ with $|K| = 2^m$, if
$\mathrm{Tr}_{K/\mathbb{F}_2}(N / t^2) = 1$ ($t \neq 0$), then $X^2 + t X + N$ has no root in
$K$. -/
theorem not_exists_root_quadratic_of_trace_eq_one
    (K : Type*) [Field K] [Finite K] [CharP K 2] [Algebra (ZMod 2) K]
    {t N : K} (ht : t ≠ 0)
    (htr : Algebra.trace (ZMod 2) K (N / t ^ 2) = 1) :
    ¬ ∃ r : K, r ^ 2 + t * r + N = 0 := by
  rintro ⟨r, hr⟩
  have hrel : (r / t) ^ 2 + (r / t) = N / t ^ 2 := by
    have h1 : (r ^ 2 + t * r + N) / t ^ 2 = 0 := by rw [hr, zero_div]
    have h2 : (r / t) ^ 2 + (r / t) + N / t ^ 2 = 0 := by
      calc (r / t) ^ 2 + (r / t) + N / t ^ 2
          = (r ^ 2 + t * r + N) / t ^ 2 := by field_simp [ht]
        _ = 0 := h1
    exact CharTwo.add_eq_zero.mp h2
  have htr0 : Algebra.trace (ZMod 2) K (N / t ^ 2) = 0 := by
    rw [← hrel, map_add]
    have hsq : Algebra.trace (ZMod 2) K ((r / t) ^ 2) =
        Algebra.trace (ZMod 2) K (r / t) := by
      simpa [Nat.card_zmod] using trace_pow_natCard (ZMod 2) K (r / t)
    rw [hsq, CharTwo.add_self_eq_zero]
  rw [htr] at htr0
  exact one_ne_zero htr0

/-- Over a finite field $K$ with $|K| = 2^m$ and $m$ odd, $\mathrm{Tr}_{K/\mathbb{F}_2}(1) = 1$. -/
theorem trace_zmod_two_one_of_odd
    (K : Type*) [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : Odd m) (hq : Nat.card K = 2 ^ m) :
    Algebra.trace (ZMod 2) K 1 = 1 := by
  have hfin : Module.finrank (ZMod 2) K = m := by
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hq, Nat.card_zmod] at hcard
    exact Nat.pow_right_injective (by omega) hcard.symm
  rw [← map_one (algebraMap (ZMod 2) K), Algebra.trace_algebraMap, hfin]
  rcases hm with ⟨k, rfl⟩
  simp [CharTwo.two_eq_zero]

/-- Over a finite field $K$ with $|K| = 2^m$ and $m$ odd, the sum of $v \in K^\times$ satisfying
$\mathrm{Tr}_{K/\mathbb{F}_2}(v^{-1}) = 1$ equals $1$. -/
theorem sum_inv_trace_eq_one_self
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : Odd m) (hq : Nat.card K = 2 ^ m) :
    ∑ v ∈ univ.filter (fun v : K ↦ v ≠ 0 ∧ Algebra.trace (ZMod 2) K v⁻¹ = 1), v = 1 := by
  have hfin : Module.finrank (ZMod 2) K = m := by
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hq, Nat.card_zmod] at hcard
    exact Nat.pow_right_injective (by omega) hcard.symm
  have hcardK : Fintype.card K = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, hq]
  have hm_pos : 0 < m := Odd.pos hm
  have hind : ∀ v : K, v ≠ 0 →
      (if Algebra.trace (ZMod 2) K v⁻¹ = 1 then v else 0) =
        v * algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K v⁻¹) := fun v _ ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Algebra.trace (ZMod 2) K v⁻¹) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hstep1 :
      ∑ v ∈ univ.filter (fun v : K ↦ v ≠ 0 ∧ Algebra.trace (ZMod 2) K v⁻¹ = 1), v =
        ∑ v ∈ univ.erase (0 : K),
          v * algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K v⁻¹) := by
    have hfilt : (univ.filter fun v : K ↦ v ≠ 0 ∧ Algebra.trace (ZMod 2) K v⁻¹ = 1) =
        (univ.erase (0 : K)).filter (fun v : K ↦ Algebra.trace (ZMod 2) K v⁻¹ = 1) := by
      ext v
      simp [and_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact hind v (Finset.ne_of_mem_erase hv)
  rw [hstep1]
  have hexp : ∀ v : K,
      v * algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K v⁻¹) =
        ∑ i ∈ Finset.range m, v * (v⁻¹) ^ (2 ^ i) := fun v ↦ by
    rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K v⁻¹, hfin, Nat.card_zmod,
      Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have h0mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm_pos
  rw [Finset.sum_eq_single_of_mem 0 h0mem]
  · simp only [pow_zero, pow_one]
    have hmul : ∀ v ∈ univ.erase (0 : K), v * v⁻¹ = 1 := fun v hv ↦
      mul_inv_cancel₀ (Finset.ne_of_mem_erase hv)
    rw [Finset.sum_congr rfl hmul, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcardK, nsmul_one, Nat.cast_sub (Nat.one_le_two_pow)]
    have h2m : ((2 ^ m : ℕ) : K) = 0 := by
      push_cast
      rw [CharTwo.two_eq_zero, zero_pow hm_pos.ne']
    rw [h2m, zero_sub, CharTwo.neg_eq, Nat.cast_one]
  · intro i hi hi0
    rw [Finset.mem_range] at hi
    have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    have hrew : ∀ v ∈ univ.erase (0 : K), v * (v⁻¹) ^ (2 ^ i) = (v⁻¹) ^ (2 ^ i - 1) := fun v hv ↦ by
      have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
      have hsplit : 2 ^ i = (2 ^ i - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
      have hpow_succ : (v⁻¹) ^ (2 ^ i) = (v⁻¹) ^ (2 ^ i - 1) * v⁻¹ := by
        calc (v⁻¹) ^ (2 ^ i) = (v⁻¹) ^ ((2 ^ i - 1) + 1) := by rw [← hsplit]
          _ = (v⁻¹) ^ (2 ^ i - 1) * v⁻¹ := pow_succ (v⁻¹) (2 ^ i - 1)
      calc v * (v⁻¹) ^ (2 ^ i)
          = v * ((v⁻¹) ^ (2 ^ i - 1) * v⁻¹) := by rw [hpow_succ]
        _ = (v * v⁻¹) * (v⁻¹) ^ (2 ^ i - 1) := by ring
        _ = (v⁻¹) ^ (2 ^ i - 1) := by rw [mul_inv_cancel₀ hv0, one_mul]
    rw [Finset.sum_congr rfl hrew]
    have hbij : ∑ v ∈ univ.erase (0 : K), (v⁻¹) ^ (2 ^ i - 1) =
        ∑ w ∈ univ.erase (0 : K), w ^ (2 ^ i - 1) := by
      refine Finset.sum_bij (fun v _ ↦ v⁻¹) ?_ ?_ ?_ ?_
      · intro v hv
        simp [Finset.ne_of_mem_erase hv]
      · intro v₁ _ v₂ _ h
        exact inv_injective h
      · intro w hw
        refine ⟨w⁻¹, ?_, inv_inv w⟩
        simp [Finset.ne_of_mem_erase hw]
      · intro _ _; rfl
    rw [hbij]
    have hlt : 2 ^ i - 1 < Fintype.card K - 1 := by
      rw [hcardK]
      have hpow_lt : 2 ^ i < 2 ^ m := Nat.pow_lt_pow_right (by omega) hi
      have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      omega
    have htot : ∑ w : K, w ^ (2 ^ i - 1) = 0 :=
      FiniteField.sum_pow_lt_card_sub_one K (2 ^ i - 1) hlt
    have hpos_exp : 2 ^ i - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ i := Nat.le_self_pow hi_pos.ne' 2
      omega
    rw [← Finset.add_sum_erase univ (fun w : K ↦ w ^ (2 ^ i - 1)) (Finset.mem_univ 0),
      zero_pow hpos_exp, zero_add] at htot
    exact htot

/-- Over a finite field $K$ with $|K| = 2^m$ and $m \ge 3$ odd, the sum of all $N \in K$ satisfying
$\mathrm{Tr}_{K/\mathbb{F}_2}(N) = 1$ equals $0$. -/
theorem sum_trace_eq_one_eq_zero
    (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hq : Nat.card K = 2 ^ m) :
    ∑ N ∈ univ.filter (fun N : K ↦ Algebra.trace (ZMod 2) K N = 1), N = 0 := by
  classical
  have hbij : ∑ N ∈ univ.filter (fun N : K ↦ Algebra.trace (ZMod 2) K N = 1), N =
      ∑ v ∈ univ.filter (fun v : K ↦ v ≠ 0 ∧ Algebra.trace (ZMod 2) K v⁻¹ = 1), v⁻¹ := by
    refine Finset.sum_bij (fun N _ ↦ N⁻¹) ?_ ?_ ?_ ?_
    · intro N hN
      have hN1 : Algebra.trace (ZMod 2) K N = 1 := (Finset.mem_filter.mp hN).2
      have hN0 : N ≠ 0 := by
        rintro rfl
        simp at hN1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero hN0, by simpa using hN1⟩
    · intro N₁ _ N₂ _ h
      exact inv_injective h
    · intro v hv
      obtain ⟨_, _, hv1⟩ := Finset.mem_filter.mp hv
      refine ⟨v⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv1⟩, inv_inv v⟩
    · intro a _; exact (inv_inv a).symm
  rw [hbij]
  have hcardK : Fintype.card K = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, hq]
  have hfin : Module.finrank (ZMod 2) K = m := by
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hq, Nat.card_zmod] at hcard
    exact Nat.pow_right_injective (by omega) hcard.symm
  have hind : ∀ v : K, v ≠ 0 →
      (if Algebra.trace (ZMod 2) K v⁻¹ = 1 then v⁻¹ else 0) =
        v⁻¹ * algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K v⁻¹) := fun v _ ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Algebra.trace (ZMod 2) K v⁻¹) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hstep1 :
      ∑ v ∈ univ.filter (fun v : K ↦ v ≠ 0 ∧ Algebra.trace (ZMod 2) K v⁻¹ = 1), v⁻¹ =
        ∑ v ∈ univ.erase (0 : K),
          v⁻¹ * algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K v⁻¹) := by
    have hfilt : (univ.filter fun v : K ↦ v ≠ 0 ∧ Algebra.trace (ZMod 2) K v⁻¹ = 1) =
        (univ.erase (0 : K)).filter (fun v : K ↦ Algebra.trace (ZMod 2) K v⁻¹ = 1) := by
      ext v
      simp [and_comm]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact hind v (Finset.ne_of_mem_erase hv)
  rw [hstep1]
  have hexp : ∀ v : K,
      v⁻¹ * algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K v⁻¹) =
        ∑ i ∈ Finset.range m, (v⁻¹) ^ (2 ^ i + 1) := fun v ↦ by
    rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K v⁻¹, hfin, Nat.card_zmod,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hbij2 : ∑ v ∈ univ.erase (0 : K), (v⁻¹) ^ (2 ^ i + 1) =
      ∑ w ∈ univ.erase (0 : K), w ^ (2 ^ i + 1) := by
    refine Finset.sum_bij (fun v _ ↦ v⁻¹) ?_ ?_ ?_ ?_
    · intro v hv; simp [Finset.ne_of_mem_erase hv]
    · intro v₁ _ v₂ _ h; exact inv_injective h
    · intro w hw; refine ⟨w⁻¹, by simp [Finset.ne_of_mem_erase hw], inv_inv w⟩
    · intro _ _; rfl
  rw [hbij2]
  have hlt : 2 ^ i + 1 < Fintype.card K - 1 := by
    rw [hcardK]
    rcases hm with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hpow_le : 2 ^ i ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2k : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
    have hge4 : 4 ≤ 2 ^ (2 * k) := by
      have : 2 ≤ 2 * k := by omega
      exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) this)
    rw [h2k]
    omega
  have htot : ∑ w : K, w ^ (2 ^ i + 1) = 0 :=
    FiniteField.sum_pow_lt_card_sub_one K (2 ^ i + 1) hlt
  rw [← Finset.add_sum_erase univ (fun w : K ↦ w ^ (2 ^ i + 1)) (Finset.mem_univ 0),
    zero_pow (by positivity), zero_add] at htot
  exact htot

end QuadraticAndCharTwo

end Papers.arxiv_2608_10776
