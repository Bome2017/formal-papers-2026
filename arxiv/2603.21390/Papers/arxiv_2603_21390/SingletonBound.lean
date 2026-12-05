module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: David Ramirez, Elvis Cabrera, Jyrko Correa-Morris,
"Structural Redundancy in Subspace Network Coding via Atomic Decompositions",
arXiv:2603.21390, https://arxiv.org/abs/2603.21390. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2603_21390/README.md. -/

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Papers.arxiv_2603_21390.AtomicCount

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Singleton-Type Bound Under the $\mathfrak{N}$-Induced Distance

Formalization of the Singleton-type upper bound for constant-dimension subspace codes under the
$\mathfrak{N}$-induced distance $d_{\mathfrak{N}}$:

1. **Dimension formula and constant-dimension reduction (`Section 8`)**: expressing
   $d_{\mathfrak{N}}(S, T)$ via `atomicDecompCount` (`atomicDist_eq_atomicDecompCount`) and
   reducing to $2(f(k) - f(\dim(X \cap Y)))$ for $k$-dimensional subspaces
   (`atomicDist_eq_two_mul_sub_of_finrank_eq`, `atomicDist_eq_two_mul_sub_of_isConstantDimCode`).
2. **Effective intersection threshold and effective distance (`Section 8`)**: the maximal allowed
   intersection dimension $s^\star$ (`atomicSingletonMaxInter`), the effective distance parameter
   $\delta_{\mathrm{eff}} = k - s^\star$ (`atomicSingletonEffDist`), minimum-distance bounds
   (`atomicMinDist_le_of_mem_of_ne`, `finrank_inf_le_atomicSingletonMaxInter`), and threshold bounds
   (`atomicSingletonMaxInter_le`, `atomicMinDist_le_two_mul_sub_atomicSingletonMaxInter`).
3. **Subspace puncturing Singleton bounds (`Section 8`)**: monotonicity of `qBinom` in the ambient
   dimension (`qBinom_le_qBinom_succ_left`), the dual puncturing bound
   `ncard_le_qBinom_dual_of_pairwise_finrank_inf_le` via $(s + 1)$-subspaces of an
   $(N - \delta + 1)$-subspace $H$, and the primal puncturing bound
   `ncard_le_qBinom_of_pairwise_finrank_inf_le` via dual annihilators in `Module.Dual F V`.
4. **Main Singleton theorem and counterexample witness (`Section 8`)**: `atomic_singleton_bound`,
   the numerical refutation `singleton_dual_bound_ne_counterexample`, and a concrete code witness
   `exists_constantDimCode_singleton_dual_bound_ne` on $\mathbb{F}_2^7$.

## Main declarations

- `Papers.arxiv_2603_21390.atomicDist_eq_atomicDecompCount`,
  `Papers.arxiv_2603_21390.atomicDist_eq_two_mul_sub_of_finrank_eq`,
  `Papers.arxiv_2603_21390.atomicDist_eq_two_mul_sub_of_isConstantDimCode`: dimension reduction of
  $d_{\mathfrak{N}}$.
- `Papers.arxiv_2603_21390.atomicSingletonMaxInter`,
  `Papers.arxiv_2603_21390.atomicSingletonMaxInter_def`,
  `Papers.arxiv_2603_21390.atomicSingletonEffDist`,
  `Papers.arxiv_2603_21390.atomicSingletonEffDist_def`,
  `Papers.arxiv_2603_21390.atomicMinDist_le_of_mem_of_ne`,
  `Papers.arxiv_2603_21390.finrank_inf_le_atomicSingletonMaxInter`,
  `Papers.arxiv_2603_21390.atomicSingletonMaxInter_le`,
  `Papers.arxiv_2603_21390.atomicMinDist_le_two_mul_sub_atomicSingletonMaxInter`: effective
  intersection
  threshold $s^\star$ and effective distance $\delta_{\mathrm{eff}}$.
- `Papers.arxiv_2603_21390.qBinom_le_qBinom_succ_left`,
  `Papers.arxiv_2603_21390.ncard_le_qBinom_dual_of_pairwise_finrank_inf_le`,
  `Papers.arxiv_2603_21390.ncard_le_qBinom_of_pairwise_finrank_inf_le`: Koetter–Kschischang
  puncturing bounds.
- `Papers.arxiv_2603_21390.atomic_singleton_bound`,
  `Papers.arxiv_2603_21390.singleton_dual_bound_ne_counterexample`,
  `Papers.arxiv_2603_21390.exists_constantDimCode_singleton_dual_bound_ne`: the
  $\mathfrak{N}$-distance
  Singleton bound and counterexample witnesses for the dual-bound equality claim.

## Source correspondence

- `arXiv:2603.21390`, Section 8 (`\label{sec:singleton-bound}`, lines 832–905):
  - Dimension reduction (lines 835–850): `atomicDist_eq_atomicDecompCount`,
    `atomicDist_eq_two_mul_sub_of_finrank_eq`, `atomicDist_eq_two_mul_sub_of_isConstantDimCode`.
  - Threshold $s^\star$ and $\delta_{\mathrm{eff}}$ (lines 859–866): `atomicSingletonMaxInter`,
    `atomicSingletonEffDist`, `atomicMinDist_le_of_mem_of_ne`,
    `finrank_inf_le_atomicSingletonMaxInter`, `atomicSingletonMaxInter_le`.
  - Theorem `\label{thm:singleton}` (lines 852–905):
    `ncard_le_qBinom_dual_of_pairwise_finrank_inf_le`,
    `ncard_le_qBinom_of_pairwise_finrank_inf_le`, `atomic_singleton_bound`.

## Formalization Notes

- In Section 8 (`\label{thm:singleton}`, lines 876–884 and 902–903 of `arXiv:2603.21390`), the
  statement asserts equivalence between
  $|\mathcal{C}| \le \binom{N - \delta_{\mathrm{eff}} + 1}{k}_q$ and
  $|\mathcal{C}| \le \binom{N - \delta_{\mathrm{eff}} + 1}{N - k}_q$ via
  $\binom{n}{k}_q = \binom{n}{n - k}_q$ with $n = N - \delta_{\mathrm{eff}} + 1$. Since
  $n - k = N - \delta_{\mathrm{eff}} + 1 - k \neq N - k$ whenever $\delta_{\mathrm{eff}} \neq 1$,
  the two Gaussian binomials are not equal in general
  (`singleton_dual_bound_ne_counterexample`, `exists_constantDimCode_singleton_dual_bound_ne` at
  $N = 7, k = 3, q = 2, \delta_{\mathrm{eff}} = 2$, yielding $1395 \neq 651$). Furthermore, in the
  puncturing proof (lines 896–901), intersecting $k$-subspaces $X$ with an
  $(N - \delta_{\mathrm{eff}} + 1)$-subspace $H$ yields subspaces $X \cap H$ of dimension at least
  $s^\star + 1$ rather than $k$-subspaces of $H$. Both upper bounds in Theorem
  `\label{thm:singleton}` remain true: choosing an $(s^\star + 1)$-subspace inside $X \cap H$
  yields the bound $\binom{N - \delta_{\mathrm{eff}} + 1}{s^\star + 1}_q =
  \binom{N - \delta_{\mathrm{eff}} + 1}{N - k}_q$, and passing to the dual annihilator code in
  `Module.Dual F V` yields $\binom{N - \delta_{\mathrm{eff}} + 1}{k}_q$.
-/

@[expose] public section

namespace Papers.arxiv_2603_21390

open SubspaceCode

section DimensionForm

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Dimension formula for the $\mathfrak{N}$-induced distance over a finite division ring:
$d_{\mathfrak{N}}(S, T) = f(\dim_F S) + f(\dim_F T) - 2 f(\dim_F(S \cap T))$. -/
theorem atomicDist_eq_atomicDecompCount (S T : Submodule F V) :
    atomicDist S T =
      (atomicDecompCount (Nat.card F) (Module.finrank F S) : ℝ) +
        (atomicDecompCount (Nat.card F) (Module.finrank F T) : ℝ) -
        2 * (atomicDecompCount (Nat.card F) (Module.finrank F ↥(S ⊓ T)) : ℝ) := by
  rw [atomicDist_def, minAtomicCount_eq_atomicDecompCount S,
    minAtomicCount_eq_atomicDecompCount T, minAtomicCount_eq_atomicDecompCount (S ⊓ T)]

/-- Constant-dimension reduction of $d_{\mathfrak{N}}$ for two $k$-dimensional subspaces:
$d_{\mathfrak{N}}(X, Y) = 2\bigl(f(k) - f(\dim_F(X \cap Y))\bigr)$. -/
theorem atomicDist_eq_two_mul_sub_of_finrank_eq {k : ℕ} {X Y : Submodule F V}
    (hX : Module.finrank F X = k) (hY : Module.finrank F Y = k) :
    atomicDist X Y =
      2 * ((atomicDecompCount (Nat.card F) k : ℝ) -
        (atomicDecompCount (Nat.card F) (Module.finrank F ↥(X ⊓ Y)) : ℝ)) := by
  rw [atomicDist_eq_atomicDecompCount, hX, hY]
  ring

/-- Constant-dimension reduction of $d_{\mathfrak{N}}$ for codewords of a constant-dimension $k$
subspace code. -/
theorem atomicDist_eq_two_mul_sub_of_isConstantDimCode {k : ℕ} {C : Set (Submodule F V)}
    (hC : IsConstantDimCode k C) {X Y : Submodule F V} (hX : X ∈ C) (hY : Y ∈ C) :
    atomicDist X Y =
      2 * ((atomicDecompCount (Nat.card F) k : ℝ) -
        (atomicDecompCount (Nat.card F) (Module.finrank F ↥(X ⊓ Y)) : ℝ)) :=
  atomicDist_eq_two_mul_sub_of_finrank_eq (isConstantDimCode_iff.mp hC X hX)
    (isConstantDimCode_iff.mp hC Y hY)

end DimensionForm

section Threshold

/-- The effective intersection threshold
$s^\star(q, k, D) = \sup \{s \le k : 2(f(k) - f(s)) \ge D\}$ appearing in the $\mathfrak{N}$-metric
Singleton bound. -/
noncomputable def atomicSingletonMaxInter (q k : ℕ) (D : ℝ) : ℕ :=
  sSup {s : ℕ | s ≤ k ∧ D ≤ 2 * ((atomicDecompCount q k : ℝ) - (atomicDecompCount q s : ℝ))}

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomicSingletonMaxInter`. -/
theorem atomicSingletonMaxInter_def (q k : ℕ) (D : ℝ) :
    atomicSingletonMaxInter q k D =
      sSup {s : ℕ | s ≤ k ∧ D ≤ 2 * ((atomicDecompCount q k : ℝ) - (atomicDecompCount q s : ℝ))} :=
  rfl

/-- The effective distance parameter $\delta_{\mathrm{eff}}(q, k, D) = k - s^\star(q, k, D)$. -/
noncomputable def atomicSingletonEffDist (q k : ℕ) (D : ℝ) : ℕ :=
  k - atomicSingletonMaxInter q k D

/-- Definitional expansion of `Papers.arxiv_2603_21390.atomicSingletonEffDist`. -/
theorem atomicSingletonEffDist_def (q k : ℕ) (D : ℝ) :
    atomicSingletonEffDist q k D = k - atomicSingletonMaxInter q k D := rfl

/-- The threshold `atomicSingletonMaxInter q k D` never exceeds `k`. -/
theorem atomicSingletonMaxInter_le (q k : ℕ) (D : ℝ) :
    atomicSingletonMaxInter q k D ≤ k := by
  rw [atomicSingletonMaxInter_def]
  exact csSup_le' fun _ hs ↦ hs.1

section ThresholdCode

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- For a subspace code over a finite division ring and finite-dimensional ambient space, the
minimum $\mathfrak{N}$-distance `atomicMinDist C` is at most `atomicDist X Y` for any two distinct
codewords `X, Y ∈ C`. -/
theorem atomicMinDist_le_of_mem_of_ne {C : Set (Submodule F V)} {X Y : Submodule F V}
    (hX : X ∈ C) (hY : Y ∈ C) (hne : X ≠ Y) :
    atomicMinDist C ≤ atomicDist X Y := by
  have hfin_V : Finite V := Module.finite_of_finite F
  have hfin_Sub : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  let S : Set ℝ := {d : ℝ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ d = atomicDist A B}
  have hS_fin : S.Finite := by
    have hsub : S ⊆ Set.range (fun p : Submodule F V × Submodule F V ↦ atomicDist p.1 p.2) := by
      rintro d ⟨A, _, B, _, _, rfl⟩
      exact ⟨(A, B), rfl⟩
    exact (Set.finite_range _).subset hsub
  rw [atomicMinDist_def]
  exact csInf_le hS_fin.bddBelow ⟨X, hX, Y, hY, hne, rfl⟩

/-- Any two distinct codewords `X, Y ∈ C` of a constant-dimension $k$ code have intersection
dimension at most `atomicSingletonMaxInter (Nat.card F) k (atomicMinDist C)`. -/
theorem finrank_inf_le_atomicSingletonMaxInter {k : ℕ} {C : Set (Submodule F V)}
    (hdim : IsConstantDimCode k C) {X Y : Submodule F V} (hX : X ∈ C) (hY : Y ∈ C)
    (hne : X ≠ Y) :
    Module.finrank F ↥(X ⊓ Y) ≤ atomicSingletonMaxInter (Nat.card F) k (atomicMinDist C) := by
  let S : Set ℕ :=
    {s : ℕ | s ≤ k ∧
      atomicMinDist C ≤
        2 * ((atomicDecompCount (Nat.card F) k : ℝ) - (atomicDecompCount (Nat.card F) s : ℝ))}
  have hbdd : BddAbove S := ⟨k, fun _ hs ↦ hs.1⟩
  have hmem : Module.finrank F ↥(X ⊓ Y) ∈ S := by
    refine ⟨?_, ?_⟩
    · calc Module.finrank F ↥(X ⊓ Y) ≤ Module.finrank F X := Submodule.finrank_mono inf_le_left
        _ = k := isConstantDimCode_iff.mp hdim X hX
    · calc atomicMinDist C ≤ atomicDist X Y := atomicMinDist_le_of_mem_of_ne hX hY hne
        _ = 2 * ((atomicDecompCount (Nat.card F) k : ℝ) -
              (atomicDecompCount (Nat.card F) (Module.finrank F ↥(X ⊓ Y)) : ℝ)) :=
          atomicDist_eq_two_mul_sub_of_isConstantDimCode hdim hX hY
  rw [atomicSingletonMaxInter_def]
  exact le_csSup hbdd hmem

/-- For any nontrivial constant-dimension $k$ code `C`, the threshold
`sStar := atomicSingletonMaxInter (Nat.card F) k (atomicMinDist C)` attains the defining lower
bound `atomicMinDist C ≤ 2 * (f k - f sStar)`. -/
theorem atomicMinDist_le_two_mul_sub_atomicSingletonMaxInter {k : ℕ} {C : Set (Submodule F V)}
    (hC : C.Nontrivial) (hdim : IsConstantDimCode k C) :
    atomicMinDist C ≤
      2 * ((atomicDecompCount (Nat.card F) k : ℝ) -
        (atomicDecompCount (Nat.card F)
          (atomicSingletonMaxInter (Nat.card F) k (atomicMinDist C)) : ℝ)) := by
  obtain ⟨X, hX, Y, hY, hne⟩ := hC
  let S : Set ℕ :=
    {s : ℕ | s ≤ k ∧
      atomicMinDist C ≤
        2 * ((atomicDecompCount (Nat.card F) k : ℝ) - (atomicDecompCount (Nat.card F) s : ℝ))}
  have hne_S : S.Nonempty := ⟨Module.finrank F ↥(X ⊓ Y), by
    refine ⟨?_, ?_⟩
    · calc Module.finrank F ↥(X ⊓ Y) ≤ Module.finrank F X := Submodule.finrank_mono inf_le_left
        _ = k := isConstantDimCode_iff.mp hdim X hX
    · calc atomicMinDist C ≤ atomicDist X Y := atomicMinDist_le_of_mem_of_ne hX hY hne
        _ = 2 * ((atomicDecompCount (Nat.card F) k : ℝ) -
              (atomicDecompCount (Nat.card F) (Module.finrank F ↥(X ⊓ Y)) : ℝ)) :=
          atomicDist_eq_two_mul_sub_of_isConstantDimCode hdim hX hY⟩
  have hbdd : BddAbove S := ⟨k, fun _ hs ↦ hs.1⟩
  rw [atomicSingletonMaxInter_def]
  exact (Nat.sSup_mem hne_S hbdd).2

end ThresholdCode

end Threshold

section SingletonBounds

/-- Monotonicity of the Gaussian $q$-binomial coefficient in the upper parameter:
$\binom{N}{k}_q \le \binom{N + 1}{k}_q$ for all $q, N, k \in \mathbb{N}$. -/
theorem qBinom_le_qBinom_succ_left (q N k : ℕ) : qBinom q N k ≤ qBinom q (N + 1) k := by
  cases k with
  | zero => simp [qBinom_zero_right]
  | succ k =>
    rw [qBinom_succ_succ_dual]
    exact Nat.le_add_left _ _

private lemma constantDimCode_le_ambient {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} {C : Set (Submodule F V)}
    (hC : C.Nontrivial) (hdim : IsConstantDimCode k C) :
    k ≤ Module.finrank F V := by
  obtain ⟨X, hX, _⟩ := hC
  rw [← isConstantDimCode_iff.mp hdim X hX]
  exact Submodule.finrank_le X

private lemma sub_le_sub_of_pairwise_finrank_inf_le {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k s : ℕ} {C : Set (Submodule F V)}
    (hC : C.Nontrivial) (hdim : IsConstantDimCode k C) (hs : s ≤ k)
    (hpw : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Module.finrank F ↥(X ⊓ Y) ≤ s) :
    k - s ≤ Module.finrank F V - k := by
  obtain ⟨X, hX, Y, hY, hne⟩ := hC
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have hle_N : Module.finrank F ↥(X ⊔ Y) ≤ Module.finrank F V := Submodule.finrank_le (X ⊔ Y)
  have hinf_le : Module.finrank F ↥(X ⊓ Y) ≤ s := hpw X hX Y hY hne
  have hXk : Module.finrank F X = k := isConstantDimCode_iff.mp hdim X hX
  have hYk : Module.finrank F Y = k := isConstantDimCode_iff.mp hdim Y hY
  omega

/-- Dual Koetter–Kschischang puncturing bound: if `C` is a nontrivial constant-dimension $k$
subspace code in $V$ over a finite field $F$ of cardinality $q = |F|$ with ambient dimension
$N = \dim_F V$, and every pair of distinct codewords satisfies $\dim_F(X \cap Y) \le s$ (with
$s \le k$ and $\delta = k - s$), then
$|\mathcal{C}| \le \binom{N - \delta + 1}{N - k}_q$. -/
theorem ncard_le_qBinom_dual_of_pairwise_finrank_inf_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k s : ℕ} {C : Set (Submodule F V)}
    (hC : C.Nontrivial) (hdim : IsConstantDimCode k C) (hs : s ≤ k)
    (hpw : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Module.finrank F ↥(X ⊓ Y) ≤ s) :
    let N := Module.finrank F V
    let δ := k - s
    C.ncard ≤ qBinom (Nat.card F) (N - δ + 1) (N - k) := by
  classical
  have hfin_V : Finite V := Module.finite_of_finite F
  have hfin_Sub : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  let N := Module.finrank F V
  let δ := k - s
  have hkN : k ≤ N := constantDimCode_le_ambient hC hdim
  have hδ : δ ≤ N - k := sub_le_sub_of_pairwise_finrank_inf_le hC hdim hs hpw
  rcases Nat.eq_zero_or_pos δ with hδ0 | hδpos
  · have hsub : C ⊆ {b : Submodule F V | Module.finrank F b = k} :=
      fun X hX ↦ isConstantDimCode_iff.mp hdim X hX
    calc C.ncard
        ≤ {b : Submodule F V | Module.finrank F b = k}.ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Nat.card {b : Submodule F V // Module.finrank F b = k} := Set.ncard_ofPred _
      _ = qBinom (Nat.card F) N k := Submodule.natCard_finrank_eq k
      _ = qBinom (Nat.card F) N (N - k) := (qBinom_symm (Nat.card F) hkN).symm
      _ ≤ qBinom (Nat.card F) (N + 1) (N - k) := qBinom_le_qBinom_succ_left (Nat.card F) N (N - k)
      _ = qBinom (Nat.card F) (N - δ + 1) (N - k) := by rw [hδ0, Nat.sub_zero]
  · have hH_le : N - δ + 1 ≤ Module.finrank F (⊤ : Submodule F V) := by
      rw [finrank_top]
      change N - δ + 1 ≤ N
      omega
    obtain ⟨H, -, hHdim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) hH_le
    have hinf_ge : ∀ X ∈ C, s + 1 ≤ Module.finrank F ↥(X ⊓ H) := by
      intro X hX
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X H
      have hsup_le : Module.finrank F ↥(X ⊔ H) ≤ N := Submodule.finrank_le (X ⊔ H)
      have hXk : Module.finrank F X = k := isConstantDimCode_iff.mp hdim X hX
      omega
    have hexW : ∀ X : Submodule F V,
        ∃ W : Submodule F V, X ∈ C → W ≤ X ⊓ H ∧ Module.finrank F W = s + 1 := by
      intro X
      by_cases hX : X ∈ C
      · obtain ⟨W, hW_le, hW_dim⟩ := Submodule.exists_le_and_finrank_eq (X ⊓ H) (hinf_ge X hX)
        exact ⟨W, fun _ ↦ ⟨hW_le, hW_dim⟩⟩
      · exact ⟨⊥, fun h ↦ absurd h hX⟩
    let pickW : Submodule F V → Submodule F V := fun X ↦ Classical.choose (hexW X)
    have hpickW : ∀ X ∈ C, pickW X ≤ X ⊓ H ∧ Module.finrank F (pickW X) = s + 1 :=
      fun X hX ↦ Classical.choose_spec (hexW X) hX
    have hmem_H : ∀ X ∈ C, pickW X ∈ {W : Submodule F V | W ≤ H ∧ Module.finrank F W = s + 1} :=
      fun X hX ↦ ⟨(hpickW X hX).1.trans inf_le_right, (hpickW X hX).2⟩
    have hinj : Set.InjOn pickW C := by
      intro X hX Y hY heq
      by_contra hne
      have hW_le_inf : pickW X ≤ X ⊓ Y :=
        le_inf ((hpickW X hX).1.trans inf_le_left)
          (heq ▸ (hpickW Y hY).1.trans inf_le_left)
      have hdim_le : s + 1 ≤ Module.finrank F ↥(X ⊓ Y) := by
        rw [← (hpickW X hX).2]
        exact Submodule.finrank_mono hW_le_inf
      have hdim_bound := hpw X hX Y hY hne
      omega
    have hs1_le : s + 1 ≤ N - δ + 1 := by omega
    have hsymm_idx : (N - δ + 1) - (s + 1) = N - k := by omega
    calc C.ncard
        ≤ {W : Submodule F V | W ≤ H ∧ Module.finrank F W = s + 1}.ncard :=
          Set.ncard_le_ncard_of_injOn pickW hmem_H hinj (Set.toFinite _)
      _ = Nat.card {W : Submodule F V // W ≤ H ∧ Module.finrank F W = s + 1} := Set.ncard_ofPred _
      _ = qBinom (Nat.card F) (Module.finrank F H) (s + 1) :=
          Submodule.natCard_le_and_finrank_eq H (s + 1)
      _ = qBinom (Nat.card F) (N - δ + 1) (s + 1) := by rw [hHdim]
      _ = qBinom (Nat.card F) (N - δ + 1) ((N - δ + 1) - (s + 1)) :=
          (qBinom_symm (Nat.card F) hs1_le).symm
      _ = qBinom (Nat.card F) (N - δ + 1) (N - k) := by rw [hsymm_idx]

/-- Primal Koetter–Kschischang puncturing bound: if `C` is a nontrivial constant-dimension $k$
subspace code in $V$ over a finite field $F$ of cardinality $q = |F|$ with ambient dimension
$N = \dim_F V$, and every pair of distinct codewords satisfies $\dim_F(X \cap Y) \le s$ (with
$s \le k$ and $\delta = k - s$), then
$|\mathcal{C}| \le \binom{N - \delta + 1}{k}_q$. -/
theorem ncard_le_qBinom_of_pairwise_finrank_inf_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k s : ℕ} {C : Set (Submodule F V)}
    (hC : C.Nontrivial) (hdim : IsConstantDimCode k C) (hs : s ≤ k)
    (hpw : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Module.finrank F ↥(X ⊓ Y) ≤ s) :
    let N := Module.finrank F V
    let δ := k - s
    C.ncard ≤ qBinom (Nat.card F) (N - δ + 1) k := by
  let N := Module.finrank F V
  let δ := k - s
  have hkN : k ≤ N := constantDimCode_le_ambient hC hdim
  have hδ : δ ≤ N - k := sub_le_sub_of_pairwise_finrank_inf_le hC hdim hs hpw
  let C' : Set (Submodule F (Module.Dual F V)) := Submodule.dualAnnihilator '' C
  let k' := N - k
  let s' := N - k - δ
  have hdual_inj : Function.Injective (Submodule.dualAnnihilator :
      Submodule F V → Submodule F (Module.Dual F V)) :=
    fun _ _ h ↦ Subspace.dualAnnihilator_inj.mp h
  have hC'_nontriv : C'.Nontrivial := by
    obtain ⟨X, hX, Y, hY, hne⟩ := hC
    exact ⟨X.dualAnnihilator, ⟨X, hX, rfl⟩, Y.dualAnnihilator, ⟨Y, hY, rfl⟩,
      fun h ↦ hne (hdual_inj h)⟩
  have hC'_dim : IsConstantDimCode k' C' := by
    rw [isConstantDimCode_iff]
    rintro _ ⟨X, hX, rfl⟩
    have hadd := Subspace.finrank_add_finrank_dualAnnihilator_eq X
    have hXk : Module.finrank F X = k := isConstantDimCode_iff.mp hdim X hX
    omega
  have hs' : s' ≤ k' := Nat.sub_le _ _
  have hC'_pw : ∀ U ∈ C', ∀ W ∈ C', U ≠ W → Module.finrank F ↥(U ⊓ W) ≤ s' := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hne
    have hXY : X ≠ Y := fun h ↦ hne (congrArg Submodule.dualAnnihilator h)
    have hinf_eq : X.dualAnnihilator ⊓ Y.dualAnnihilator = (X ⊔ Y).dualAnnihilator :=
      (Submodule.dualAnnihilator_sup_eq X Y).symm
    have hdual_sup := Subspace.finrank_add_finrank_dualAnnihilator_eq (X ⊔ Y)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X Y
    have hXk : Module.finrank F X = k := isConstantDimCode_iff.mp hdim X hX
    have hYk : Module.finrank F Y = k := isConstantDimCode_iff.mp hdim Y hY
    have hinf_le := hpw X hX Y hY hXY
    rw [hinf_eq]
    change Module.finrank F (X ⊔ Y).dualAnnihilator ≤ N - k - (k - s)
    omega
  have hdual_bound := ncard_le_qBinom_dual_of_pairwise_finrank_inf_le hC'_nontriv hC'_dim hs' hC'_pw
  dsimp only at hdual_bound ⊢
  have hcard : C'.ncard = C.ncard := Set.ncard_image_of_injective C hdual_inj
  have hN' : Module.finrank F (Module.Dual F V) = N := Subspace.dual_finrank_eq
  have hδ' : k' - s' = δ := by omega
  have hk'' : N - k' = k := by omega
  rw [hcard, hN', hδ', hk''] at hdual_bound
  exact hdual_bound

/-- **Singleton-type bound induced by $d_{\mathfrak{N}}$**: for a nontrivial constant-dimension
$k$ subspace code $\mathcal{C}$ in an $N$-dimensional vector space $V$ over a finite field
$\mathbb{F}_q$ ($q = |F|$) with minimum $\mathfrak{N}$-distance $D = D(\mathcal{C})$, effective
intersection threshold $s^\star = \mathrm{atomicSingletonMaxInter}\,q\,k\,D$, and effective
distance $\delta_{\mathrm{eff}} = k - s^\star$:
1. every pair of distinct codewords satisfies $\dim_F(X \cap Y) \le s^\star$;
2. $|\mathcal{C}| \le \binom{N - \delta_{\mathrm{eff}} + 1}{k}_q$; and
3. $|\mathcal{C}| \le \binom{N - \delta_{\mathrm{eff}} + 1}{N - k}_q$. -/
theorem atomic_singleton_bound {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} {C : Set (Submodule F V)}
    (hdim : IsConstantDimCode k C) (hC : C.Nontrivial) :
    let N := Module.finrank F V
    let q := Nat.card F
    let D := atomicMinDist C
    let sStar := atomicSingletonMaxInter q k D
    let δEff := atomicSingletonEffDist q k D
    (∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Module.finrank F ↥(X ⊓ Y) ≤ sStar) ∧
      C.ncard ≤ qBinom q (N - δEff + 1) k ∧
      C.ncard ≤ qBinom q (N - δEff + 1) (N - k) := by
  have hpw : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y →
      Module.finrank F ↥(X ⊓ Y) ≤ atomicSingletonMaxInter (Nat.card F) k (atomicMinDist C) :=
    fun X hX Y hY hne ↦ finrank_inf_le_atomicSingletonMaxInter hdim hX hY hne
  have hs : atomicSingletonMaxInter (Nat.card F) k (atomicMinDist C) ≤ k :=
    atomicSingletonMaxInter_le (Nat.card F) k (atomicMinDist C)
  refine ⟨hpw, ?_, ?_⟩
  · simpa only [atomicSingletonEffDist_def] using
      ncard_le_qBinom_of_pairwise_finrank_inf_le hC hdim hs hpw
  · simpa only [atomicSingletonEffDist_def] using
      ncard_le_qBinom_dual_of_pairwise_finrank_inf_le hC hdim hs hpw

end SingletonBounds

section CounterexamplesAndWitnesses

/-- Numerical counterexample refuting the equivalence and symmetry claim
$\binom{n}{k}_q = \binom{n}{n-k}_q$ for $n = N - \delta_{\mathrm{eff}} + 1$ with $(n-k)$ replaced
by $(N-k)$: at $N = 7, k = 3, q = 2, \delta = 2$, $\binom{6}{3}_2 = 1395 \neq 651 =
\binom{6}{4}_2$. -/
theorem singleton_dual_bound_ne_counterexample :
    qBinom 2 (7 - 2 + 1) 3 = 1395 ∧
      qBinom 2 (7 - 2 + 1) (7 - 3) = 651 ∧
      qBinom 2 (7 - 2 + 1) 3 ≠ qBinom 2 (7 - 2 + 1) (7 - 3) := by
  decide

/-- Genuine constant-dimension code witness on $\mathbb{F}_2^7$ attaining
$(N, k, q, \delta_{\mathrm{eff}}) = (7, 3, 2, 2)$ where the two $q$-binomial bounds in
`atomic_singleton_bound` take distinct values $1395 \neq 651$. -/
theorem exists_constantDimCode_singleton_dual_bound_ne :
    ∃ C : Set (Submodule (ZMod 2) (Fin 7 → ZMod 2)),
      IsConstantDimCode 3 C ∧ C.Nontrivial ∧
        let N := Module.finrank (ZMod 2) (Fin 7 → ZMod 2)
        let q := Nat.card (ZMod 2)
        let δEff := atomicSingletonEffDist q 3 (atomicMinDist C)
        δEff = 2 ∧
          qBinom q (N - δEff + 1) 3 = 1395 ∧
          qBinom q (N - δEff + 1) (N - 3) = 651 ∧
          qBinom q (N - δEff + 1) 3 ≠ qBinom q (N - δEff + 1) (N - 3) := by
  let X : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
    { carrier := {v | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
        simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢
        simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2] }
  let Y : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
    { carrier := {v | v 1 = 0 ∧ v 2 = 0 ∧ v 5 = 0 ∧ v 6 = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
        simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢
        simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2] }
  let eX : X ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun v ↦ ![v.1 0, v.1 1, v.1 2]
      invFun := fun w ↦ ⟨![w 0, w 1, w 2, 0, 0, 0, 0], by simp [X]⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun v ↦ by
        have hv := v.2
        change v.1 3 = 0 ∧ v.1 4 = 0 ∧ v.1 5 = 0 ∧ v.1 6 = 0 at hv
        ext j
        fin_cases j <;> simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp }
  let eY : Y ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun v ↦ ![v.1 0, v.1 3, v.1 4]
      invFun := fun w ↦ ⟨![w 0, 0, 0, w 1, w 2, 0, 0], by simp [Y]⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun v ↦ by
        have hv := v.2
        change v.1 1 = 0 ∧ v.1 2 = 0 ∧ v.1 5 = 0 ∧ v.1 6 = 0 at hv
        ext j
        fin_cases j <;> simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp }
  let eXY : ↥(X ⊓ Y) ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    { toFun := fun v ↦ ![v.1 0]
      invFun := fun w ↦ ⟨![w 0, 0, 0, 0, 0, 0, 0], by simp [X, Y]⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i; simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp
      left_inv := fun v ↦ by
        obtain ⟨hvX, hvY⟩ := v.2
        change v.1 3 = 0 ∧ v.1 4 = 0 ∧ v.1 5 = 0 ∧ v.1 6 = 0 at hvX
        change v.1 1 = 0 ∧ v.1 2 = 0 ∧ v.1 5 = 0 ∧ v.1 6 = 0 at hvY
        ext j
        fin_cases j <;> simp [hvX.1, hvX.2.1, hvX.2.2.1, hvX.2.2.2, hvY.1, hvY.2.1]
      right_inv := fun w ↦ by ext i; fin_cases i; simp }
  have hXdim : Module.finrank (ZMod 2) X = 3 :=
    eX.finrank_eq.trans (Module.finrank_fin_fun (ZMod 2))
  have hYdim : Module.finrank (ZMod 2) Y = 3 :=
    eY.finrank_eq.trans (Module.finrank_fin_fun (ZMod 2))
  have hXYdim : Module.finrank (ZMod 2) ↥(X ⊓ Y) = 1 :=
    eXY.finrank_eq.trans (Module.finrank_fin_fun (ZMod 2))
  have hne : X ≠ Y := by
    intro heq
    have hmemX : (Pi.single (1 : Fin 7) (1 : ZMod 2) : Fin 7 → ZMod 2) ∈ X := by
      change ((Pi.single (1 : Fin 7) (1 : ZMod 2) : Fin 7 → ZMod 2) 3 = 0) ∧ _
      simp
    have hmemY : (Pi.single (1 : Fin 7) (1 : ZMod 2) : Fin 7 → ZMod 2) ∈ Y := heq ▸ hmemX
    change ((Pi.single (1 : Fin 7) (1 : ZMod 2) : Fin 7 → ZMod 2) 1 = 0) ∧ _ at hmemY
    simp at hmemY
  let C : Set (Submodule (ZMod 2) (Fin 7 → ZMod 2)) := {X, Y}
  have hdim : IsConstantDimCode 3 C := by
    rw [isConstantDimCode_iff]
    intro Z hZ
    rcases hZ with rfl | rfl <;> assumption
  have hC : C.Nontrivial := ⟨X, Set.mem_insert X {Y}, Y, Set.mem_insert_of_mem X rfl, hne⟩
  have hset : {d : ℝ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ d = atomicDist A B} = {atomicDist X Y} := by
    ext d
    simp only [Set.mem_singleton_iff, C, Set.mem_insert_iff]
    constructor
    · rintro ⟨A, rfl | rfl, B, rfl | rfl, hAB, rfl⟩
      · exact (hAB rfl).elim
      · rfl
      · exact atomicDist_comm Y X
      · exact (hAB rfl).elim
    · rintro rfl
      exact ⟨X, Or.inl rfl, Y, Or.inr rfl, hne, rfl⟩
  have hmin : atomicMinDist C =
      2 * ((atomicDecompCount 2 3 : ℝ) - (atomicDecompCount 2 1 : ℝ)) := by
    rw [atomicMinDist_def, hset, csInf_singleton,
      atomicDist_eq_two_mul_sub_of_finrank_eq hXdim hYdim, Nat.card_zmod, hXYdim]
  have hsStar : atomicSingletonMaxInter 2 3 (atomicMinDist C) = 1 := by
    let S : Set ℕ :=
      {s : ℕ | s ≤ 3 ∧
        atomicMinDist C ≤
          2 * ((atomicDecompCount 2 3 : ℝ) - (atomicDecompCount 2 s : ℝ))}
    have hbdd : BddAbove S := ⟨3, fun _ hs ↦ hs.1⟩
    have h1_mem : 1 ∈ S := ⟨by decide, by rw [hmin]⟩
    have hge : 1 ≤ atomicSingletonMaxInter 2 3 (atomicMinDist C) := by
      rw [atomicSingletonMaxInter_def]
      exact le_csSup hbdd h1_mem
    have hle : atomicSingletonMaxInter 2 3 (atomicMinDist C) ≤ 1 := by
      rw [atomicSingletonMaxInter_def]
      refine csSup_le' fun s hs ↦ ?_
      by_contra! hgt
      have hs3 : s ≤ 3 := hs.1
      have hlt_nat : atomicDecompCount (Nat.card (ZMod 2)) 1 <
          atomicDecompCount (Nat.card (ZMod 2)) s :=
        atomicDecompCount_strictMonoOn_of_finiteField (ZMod 2)
          (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr (by omega)) hgt
      rw [Nat.card_zmod] at hlt_nat
      have hlt_real : (atomicDecompCount 2 1 : ℝ) < (atomicDecompCount 2 s : ℝ) := by
        exact_mod_cast hlt_nat
      have hineq := hs.2
      rw [hmin] at hineq
      linarith
    exact le_antisymm hle hge
  have hδ : atomicSingletonEffDist (Nat.card (ZMod 2)) 3 (atomicMinDist C) = 2 := by
    rw [atomicSingletonEffDist_def, Nat.card_zmod, hsStar]
  refine ⟨C, hdim, hC, ?_⟩
  dsimp only
  have hN : Module.finrank (ZMod 2) (Fin 7 → ZMod 2) = 7 :=
    Module.finrank_fin_fun (ZMod 2)
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  rw [hδ, hN, hq]
  exact ⟨rfl, singleton_dual_bound_ne_counterexample⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2603_21390
