module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Berezowski, Artur Sowa, Jonas
   Fransson, "Two-site Bose-Hubbard hopping and Schrödinger cat states", arXiv:2605.04598 (v1),
   https://arxiv.org/abs/2605.04598. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Papers.arxiv_2605_04598.Basic

/-!
# The Two-Site Bose-Hubbard Dimer and $k$-Particle Subspaces

This module formalizes Section II of Berezowski, Sowa, and Fransson,
*"Two-site Bose-Hubbard hopping and Schrödinger cat states"* (`arXiv:2605.04598v1`).

We define the two-site Bose-Hubbard dimer on prime lattice sites $2$ and $3$, its hopping
Hamiltonian $\mathcal{H} = \hat{a}_2^\dagger \hat{a}_3 + \hat{a}_3^\dagger \hat{a}_2$, the
$k$-particle dimer subspaces $\mathbb{H}^{\odot k} = \mathrm{span}\{|2^\alpha 3^{k-\alpha}\rangle :
\alpha = 0, \dots, k\}$, their invariance under $\mathcal{H}$, and the $(k+1) \times (k+1)$
symmetric tridiagonal spin-$x$ matrix representation of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$.

## Main declarations

* `Papers.arxiv_2605_04598.dimerNumberOp`: the two-site total number operator
  $\hat{N} = \hat{N}_2 + \hat{N}_3$.
* `Papers.arxiv_2605_04598.hoppingH`: the two-site Bose-Hubbard dimer hopping Hamiltonian
  $\mathcal{H} = \hat{a}_2^\dagger \hat{a}_3 + \hat{a}_3^\dagger \hat{a}_2$.
* `Papers.arxiv_2605_04598.dimerKet`, `Papers.arxiv_2605_04598.dimerBasisKet`,
  `Papers.arxiv_2605_04598.dimerSubspace`: the two-site basis states $|2^\alpha 3^\beta\rangle$
  and the $k$-particle subspace $\mathbb{H}^{\odot k}$.
* `Papers.arxiv_2605_04598.hoppingH_mapsTo_dimerSubspace`: invariance of $\mathbb{H}^{\odot k}$
  under $\mathcal{H}$.
* `Papers.arxiv_2605_04598.hoppingMatrix`,
  `Papers.arxiv_2605_04598.hoppingH_dimerBasisKet_eq_sum`,
  `Papers.arxiv_2605_04598.inner_dimerBasisKet_hoppingH`: the $(k+1) \times (k+1)$ tridiagonal
  spin-$x$ matrix representation of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$.
-/

public section

namespace Papers.arxiv_2605_04598

open scoped ENNReal BigOperators ComplexOrder InnerProductSpace
open Complex

/-! ## Section II: The Bose-Hubbard Dimer -/

scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma mul_apply_eq_comp (A B : Module.End ℂ FockCore) (v : FockCore) :
    (A * B) v = A (B v) := rfl

private lemma padicValNat_mul {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private lemma Nat.Prime.multiplicity_self {p : ℕ} (hp : 1 < p) :
    padicValNat p p = 1 := by
  rw [Nat.padicValNat_def]
  exact Nat.multiplicity_self hp

private lemma padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) :
    padicValNat p n = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

private lemma padicValNat_prime_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    padicValNat p (p ^ k) = k := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero =>
    rw [pow_zero]
    exact padicValNat_eq_zero_of_not_dvd hp.not_dvd_one
  | succ k ih =>
    rw [pow_succ, padicValNat_mul (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih,
      Nat.Prime.multiplicity_self hp.one_lt]

/-- The two-site dimer total number operator
$\hat{N} = \hat{N}_2 + \hat{N}_3 = \hat{a}_2^\dagger \hat{a}_2 + \hat{a}_3^\dagger \hat{a}_3$. -/
noncomputable def dimerNumberOp : Module.End ℂ FockCore :=
  numberOp 2 + numberOp 3

lemma dimerNumberOp_def : dimerNumberOp = numberOp 2 + numberOp 3 := by rfl

/-- The two-site Bose-Hubbard dimer hopping Hamiltonian
$\mathcal{H} = \hat{a}_2^\dagger \hat{a}_3 + \hat{a}_3^\dagger \hat{a}_2$. -/
noncomputable def hoppingH : Module.End ℂ FockCore :=
  createOp 2 * annihilOp 3 + createOp 3 * annihilOp 2

lemma hoppingH_def : hoppingH = createOp 2 * annihilOp 3 + createOp 3 * annihilOp 2 := by rfl

/-- The dimer hopping Hamiltonian $\mathcal{H}$ is formally self-adjoint with respect to the
Fock inner product. -/
theorem inner_hoppingH_left (u v : FockCore) :
    ⟪toHilbert (hoppingH u), toHilbert v⟫_ℂ =
      ⟪toHilbert u, toHilbert (hoppingH v)⟫_ℂ := by
  rw [hoppingH_def, LinearMap.add_apply, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, map_add, map_add,
    inner_add_left, inner_add_right, inner_createOp_left, inner_annihilOp_left,
    inner_createOp_left, inner_annihilOp_left, add_comm]

/-- The positive integer $2^\alpha 3^\beta \in \mathbb{N}_+$ indexing the dimer state with
$\alpha$ bosons at site $2$ and $\beta$ bosons at site $3$. -/
def dimerIndex (α β : ℕ) : ℕ+ :=
  mkPNat (2 ^ α * 3 ^ β) (by positivity)

lemma dimerIndex_def (α β : ℕ) : dimerIndex α β = mkPNat (2 ^ α * 3 ^ β) (by positivity) := by rfl

lemma coe_dimerIndex (α β : ℕ) : ((dimerIndex α β : ℕ+) : ℕ) = 2 ^ α * 3 ^ β := by
  rw [dimerIndex_def, coe_mkPNat]

@[simp]
lemma dimerIndex_zero_zero : dimerIndex 0 0 = 1 := by
  apply PNat.eq
  simp [coe_dimerIndex]

@[simp]
lemma padicValNat_two_dimerIndex (α β : ℕ) :
    padicValNat 2 (dimerIndex α β) = α := by
  rw [coe_dimerIndex, padicValNat_mul (by positivity) (by positivity), padicValNat_prime_pow,
    padicValNat_eq_zero_of_not_dvd]
  · omega
  · intro h
    have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
    omega

@[simp]
lemma padicValNat_three_dimerIndex (α β : ℕ) :
    padicValNat 3 (dimerIndex α β) = β := by
  rw [coe_dimerIndex, padicValNat_mul (by positivity) (by positivity), padicValNat_prime_pow,
    padicValNat_eq_zero_of_not_dvd]
  · omega
  · intro h
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    omega

lemma dimerIndex_injective {α₁ β₁ α₂ β₂ : ℕ}
    (h : dimerIndex α₁ β₁ = dimerIndex α₂ β₂) : α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨?_, ?_⟩
  · have h2 := congr_arg (fun n : ℕ+ => padicValNat 2 n) h
    simpa only [padicValNat_two_dimerIndex] using h2
  · have h3 := congr_arg (fun n : ℕ+ => padicValNat 3 n) h
    simpa only [padicValNat_three_dimerIndex] using h3

@[simp]
lemma dimerIndex_eq_iff {α₁ β₁ α₂ β₂ : ℕ} :
    dimerIndex α₁ β₁ = dimerIndex α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ :=
  ⟨dimerIndex_injective, fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl⟩

/-- The dimer basis state $|2^\alpha 3^\beta\rangle \in \mathrm{FockCore}$. -/
noncomputable def dimerKet (α β : ℕ) : FockCore :=
  ket (dimerIndex α β)

lemma dimerKet_def (α β : ℕ) : dimerKet α β = ket (dimerIndex α β) := by rfl

@[simp]
lemma dimerKet_zero_zero : dimerKet 0 0 = ket 1 := by
  rw [dimerKet_def, dimerIndex_zero_zero]

@[simp]
lemma inner_dimerKet (α₁ β₁ α₂ β₂ : ℕ) :
    ⟪toHilbert (dimerKet α₁ β₁), toHilbert (dimerKet α₂ β₂)⟫_ℂ =
      if α₁ = α₂ ∧ β₁ = β₂ then 1 else 0 := by
  simp [dimerKet]

@[simp]
lemma createOp_two_dimerKet (α β : ℕ) :
    createOp 2 (dimerKet α β) =
      ((Real.sqrt ((α : ℝ) + 1) : ℝ) : ℂ) • dimerKet (α + 1) β := by
  rw [dimerKet, dimerKet, createOp_ket_of_pos (by decide), padicValNat_two_dimerIndex]
  congr 2
  apply PNat.eq
  rw [coe_mkPNat, coe_dimerIndex, coe_dimerIndex]
  rw [pow_succ]
  ring

@[simp]
lemma createOp_three_dimerKet (α β : ℕ) :
    createOp 3 (dimerKet α β) =
      ((Real.sqrt ((β : ℝ) + 1) : ℝ) : ℂ) • dimerKet α (β + 1) := by
  rw [dimerKet, dimerKet, createOp_ket_of_pos (by decide), padicValNat_three_dimerIndex]
  congr 2
  apply PNat.eq
  rw [coe_mkPNat, coe_dimerIndex, coe_dimerIndex]
  rw [pow_succ]
  ring

@[simp]
lemma annihilOp_two_dimerKet (α β : ℕ) :
    annihilOp 2 (dimerKet α β) =
      ((Real.sqrt (α : ℝ) : ℝ) : ℂ) • dimerKet (α - 1) β := by
  cases α with
  | zero =>
    rw [dimerKet, annihilOp_ket_of_not_dvd]
    · simp
    · rw [coe_dimerIndex, pow_zero, one_mul]
      intro h
      have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
      omega
  | succ α =>
    have hdvd : 2 ∣ ((dimerIndex (α + 1) β : ℕ+) : ℕ) := by
      rw [coe_dimerIndex, pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 (2 ^ α)) _
    rw [dimerKet, dimerKet, annihilOp_ket_of_dvd (by decide) _ hdvd, padicValNat_two_dimerIndex]
    congr 2
    apply PNat.eq
    rw [coe_mkPNat, coe_dimerIndex, coe_dimerIndex, Nat.add_sub_cancel]
    have hmul : 2 ^ (α + 1) * 3 ^ β = (2 ^ α * 3 ^ β) * 2 := by
      rw [pow_succ]
      ring
    rw [hmul, Nat.mul_div_cancel _ (by decide)]

@[simp]
lemma annihilOp_three_dimerKet (α β : ℕ) :
    annihilOp 3 (dimerKet α β) =
      ((Real.sqrt (β : ℝ) : ℝ) : ℂ) • dimerKet α (β - 1) := by
  cases β with
  | zero =>
    rw [dimerKet, annihilOp_ket_of_not_dvd]
    · simp
    · rw [coe_dimerIndex, pow_zero, mul_one]
      intro h
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      omega
  | succ β =>
    have hdvd : 3 ∣ ((dimerIndex α (β + 1) : ℕ+) : ℕ) := by
      rw [coe_dimerIndex, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left 3 (3 ^ β)) _
    rw [dimerKet, dimerKet, annihilOp_ket_of_dvd (by decide) _ hdvd, padicValNat_three_dimerIndex]
    congr 2
    apply PNat.eq
    rw [coe_mkPNat, coe_dimerIndex, coe_dimerIndex, Nat.add_sub_cancel]
    have hmul : 2 ^ α * 3 ^ (β + 1) = (2 ^ α * 3 ^ β) * 3 := by
      rw [pow_succ]
      ring
    rw [hmul, Nat.mul_div_cancel _ (by decide)]

@[simp]
lemma dimerNumberOp_dimerKet (α β : ℕ) :
    dimerNumberOp (dimerKet α β) = ((α : ℂ) + (β : ℂ)) • dimerKet α β := by
  rw [dimerNumberOp, LinearMap.add_apply, dimerKet, numberOp_ket, numberOp_ket,
    padicValNat_two_dimerIndex, padicValNat_three_dimerIndex, add_smul]

/-- Action of $\hat{a}_2^\dagger \hat{a}_3$ on the $k$-particle basis state
$|2^\alpha 3^{k-\alpha}\rangle$. -/
theorem createOp_two_annihilOp_three_dimerKet (k α : ℕ) (hα : α ≤ k) :
    (createOp 2 * annihilOp 3) (dimerKet α (k - α)) =
      ((Real.sqrt (((α : ℝ) + 1) * ((k : ℝ) - (α : ℝ))) : ℝ) : ℂ) •
        dimerKet (α + 1) (k - α - 1) := by
  change createOp 2 (annihilOp 3 (dimerKet α (k - α))) = _
  rw [annihilOp_three_dimerKet, map_smul, createOp_two_dimerKet, smul_smul]
  rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), Nat.cast_sub hα, mul_comm]

/-- Action of $\hat{a}_3^\dagger \hat{a}_2$ on the $k$-particle basis state
$|2^\alpha 3^{k-\alpha}\rangle$. -/
theorem createOp_three_annihilOp_two_dimerKet (k α : ℕ) (hα : α ≤ k) :
    (createOp 3 * annihilOp 2) (dimerKet α (k - α)) =
      ((Real.sqrt ((α : ℝ) * ((k : ℝ) - (α : ℝ) + 1)) : ℝ) : ℂ) •
        dimerKet (α - 1) (k - α + 1) := by
  change createOp 3 (annihilOp 2 (dimerKet α (k - α))) = _
  rw [annihilOp_two_dimerKet, map_smul, createOp_three_dimerKet, smul_smul]
  rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), Nat.cast_sub hα, mul_comm]

/-- Action of the dimer hopping Hamiltonian $\mathcal{H}$ on $|2^\alpha 3^{k-\alpha}\rangle$. -/
theorem hoppingH_dimerKet (k α : ℕ) (hα : α ≤ k) :
    hoppingH (dimerKet α (k - α)) =
      ((Real.sqrt (((α : ℝ) + 1) * ((k : ℝ) - (α : ℝ))) : ℝ) : ℂ) •
          dimerKet (α + 1) (k - α - 1) +
        ((Real.sqrt ((α : ℝ) * ((k : ℝ) - (α : ℝ) + 1)) : ℝ) : ℂ) •
          dimerKet (α - 1) (k - α + 1) := by
  rw [hoppingH, LinearMap.add_apply, createOp_two_annihilOp_three_dimerKet k α hα,
    createOp_three_annihilOp_two_dimerKet k α hα]

/-- The distinguished basis state $|2^\alpha 3^{k-\alpha}\rangle$ of the $k$-particle dimer
subspace $\mathbb{H}^{\odot k}$ for $\alpha \in \{0, \dots, k\}$. -/
noncomputable def dimerBasisKet (k : ℕ) (α : Fin (k + 1)) : FockCore :=
  dimerKet α.1 (k - α.1)

lemma dimerBasisKet_def (k : ℕ) (α : Fin (k + 1)) :
    dimerBasisKet k α = dimerKet α.1 (k - α.1) := by rfl

@[simp]
lemma inner_dimerBasisKet (k : ℕ) (i j : Fin (k + 1)) :
    ⟪toHilbert (dimerBasisKet k i), toHilbert (dimerBasisKet k j)⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [dimerBasisKet, dimerBasisKet, inner_dimerKet]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp [hij, hij']

/-- The $k$-particle dimer subspace
$\mathbb{H}^{\odot k} = \mathrm{span}\{|2^\alpha 3^{k-\alpha}\rangle : \alpha = 0, \dots, k\}$. -/
noncomputable def dimerSubspace (k : ℕ) : Submodule ℂ FockCore :=
  Submodule.span ℂ (Set.range (dimerBasisKet k))

lemma dimerSubspace_def (k : ℕ) :
    dimerSubspace k = Submodule.span ℂ (Set.range (dimerBasisKet k)) := by rfl

lemma dimerBasisKet_mem_dimerSubspace (k : ℕ) (α : Fin (k + 1)) :
    dimerBasisKet k α ∈ dimerSubspace k :=
  Submodule.subset_span ⟨α, rfl⟩

lemma dimerKet_mem_dimerSubspace {k α : ℕ} (hα : α ≤ k) :
    dimerKet α (k - α) ∈ dimerSubspace k :=
  dimerBasisKet_mem_dimerSubspace k ⟨α, Nat.lt_succ_of_le hα⟩

lemma dimerKet_mem_dimerSubspace_of_add {k α β : ℕ} (h : α + β = k) :
    dimerKet α β ∈ dimerSubspace k := by
  have hβ : β = k - α := by omega
  subst hβ
  exact dimerKet_mem_dimerSubspace (by omega)

/-- Distinct $k$-particle dimer subspaces $\mathbb{H}^{\odot k}$ and $\mathbb{H}^{\odot k'}$ are
mutually orthogonal in `FockHilbert`. -/
theorem inner_eq_zero_of_mem_dimerSubspace {k k' : ℕ} (hkk' : k ≠ k')
    {u v : FockCore} (hu : u ∈ dimerSubspace k) (hv : v ∈ dimerSubspace k') :
    ⟪toHilbert u, toHilbert v⟫_ℂ = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    induction hv using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      rw [dimerBasisKet, dimerBasisKet, inner_dimerKet]
      have hne : ¬ (i.1 = j.1 ∧ k - i.1 = k' - j.1) := by
        rintro ⟨h1, h2⟩
        have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
        have hj : j.1 ≤ k' := Nat.le_of_lt_succ j.2
        omega
      simp [hne]
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => simp [map_add, inner_add_right, hy₁, hy₂]
    | smul c y _ hy => simp [map_smul, inner_smul_right, hy]
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => simp [map_add, inner_add_left, hx₁, hx₂]
  | smul c x _ hx => simp [map_smul, inner_smul_left, hx]

/-- Every $k$-particle dimer subspace $\mathbb{H}^{\odot k}$ is invariant under the dimer hopping
Hamiltonian $\mathcal{H}$. -/
theorem hoppingH_mapsTo_dimerSubspace (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k) :
    hoppingH v ∈ dimerSubspace k := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨α, hα_lt⟩, rfl⟩
    have hα : α ≤ k := Nat.le_of_lt_succ hα_lt
    rw [dimerBasisKet, hoppingH_dimerKet k α hα]
    refine Submodule.add_mem _ ?_ ?_
    · by_cases hlt : α < k
      · exact Submodule.smul_mem _ _ (dimerKet_mem_dimerSubspace_of_add (by omega))
      · have heq : α = k := by omega
        subst heq
        simp
    · by_cases hpos : 0 < α
      · exact Submodule.smul_mem _ _ (dimerKet_mem_dimerSubspace_of_add (by omega))
      · have heq : α = 0 := by omega
        subst heq
        simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The $(k+1) \times (k+1)$ symmetric tridiagonal matrix representing
$\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$ in the distinguished basis
$\{|2^\alpha 3^{k-\alpha}\rangle\}_{\alpha=0}^k$, corresponding to the spin-$x$ projection matrix
for spin $s = k / 2$. -/
noncomputable def hoppingMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    if j.1 + 1 = i.1 then
      Real.sqrt (((j.1 : ℝ) + 1) * ((k : ℝ) - (j.1 : ℝ)))
    else if i.1 + 1 = j.1 then
      Real.sqrt ((j.1 : ℝ) * ((k : ℝ) - (j.1 : ℝ) + 1))
    else 0

lemma hoppingMatrix_def (k : ℕ) (i j : Fin (k + 1)) :
    hoppingMatrix k i j =
      if j.1 + 1 = i.1 then
        Real.sqrt (((j.1 : ℝ) + 1) * ((k : ℝ) - (j.1 : ℝ)))
      else if i.1 + 1 = j.1 then
        Real.sqrt ((j.1 : ℝ) * ((k : ℝ) - (j.1 : ℝ) + 1))
      else 0 := by rfl

/-- The tridiagonal matrix `hoppingMatrix k` of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$ is
symmetric. -/
theorem hoppingMatrix_isSymm (k : ℕ) : (hoppingMatrix k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hoppingMatrix_def]
  by_cases h1 : i.1 + 1 = j.1
  · have h2 : ¬ (j.1 + 1 = i.1) := by omega
    simp only [h1, h2, ↓reduceIte]
    congr 1
    have hj : (j.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast h1.symm
    rw [hj]
    ring
  · by_cases h2 : j.1 + 1 = i.1
    · simp only [h1, h2, ↓reduceIte]
      congr 1
      have hi : (i.1 : ℝ) = (j.1 : ℝ) + 1 := by exact_mod_cast h2.symm
      rw [hi]
      ring
    · simp [h1, h2]

/-- Expansion of $\mathcal{H}|2^\alpha 3^{k-\alpha}\rangle$ in the distinguished basis via the
entries of `hoppingMatrix k`. -/
theorem hoppingH_dimerBasisKet_eq_sum (k : ℕ) (j : Fin (k + 1)) :
    hoppingH (dimerBasisKet k j) =
      ∑ i : Fin (k + 1), (hoppingMatrix k i j : ℂ) • dimerBasisKet k i := by
  have hj : j.1 ≤ k := Nat.le_of_lt_succ j.2
  rw [dimerBasisKet, hoppingH_dimerKet k j.1 hj]
  apply ext_toHilbert_inner_ket
  intro m
  rw [map_add, inner_add_right, map_sum, inner_sum]
  by_cases hm : ∃ i : Fin (k + 1), dimerIndex i.1 (k - i.1) = m
  · rcases hm with ⟨i, rfl⟩
    have hket_i : ket (dimerIndex i.1 (k - i.1)) = dimerBasisKet k i := by
      rw [dimerBasisKet_def, dimerKet_def]
    rw [hket_i]
    have hsum :
        (∑ x : Fin (k + 1),
          ⟪toHilbert (dimerBasisKet k i),
            toHilbert ((hoppingMatrix k x j : ℂ) • dimerBasisKet k x)⟫_ℂ) =
        (hoppingMatrix k i j : ℂ) := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, inner_smul_right, inner_dimerBasisKet]
        simp
      · intro x _ hxi
        rw [map_smul, inner_smul_right, inner_dimerBasisKet]
        simp [hxi.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsum, hoppingMatrix_def]
    rw [map_smul, map_smul, inner_smul_right, inner_smul_right, dimerBasisKet,
      inner_dimerKet, inner_dimerKet]
    by_cases h1 : j.1 + 1 = i.1
    · have h3 : ¬ (i.1 = j.1 - 1 ∧ k - i.1 = k - j.1 + 1) := by omega
      have h4 : i.1 = j.1 + 1 ∧ k - i.1 = k - j.1 - 1 := by omega
      rw [ite_eq_left h4, ite_eq_right h3, ite_eq_left h1]
      ring
    · by_cases h2 : i.1 + 1 = j.1
      · have h4 : ¬ (i.1 = j.1 + 1 ∧ k - i.1 = k - j.1 - 1) := by omega
        have h3 : i.1 = j.1 - 1 ∧ k - i.1 = k - j.1 + 1 := by omega
        rw [ite_eq_right h4, ite_eq_left h3, ite_eq_right h1, ite_eq_left h2]
        ring
      · have h4 : ¬ (i.1 = j.1 + 1 ∧ k - i.1 = k - j.1 - 1) := by omega
        have h3 : ¬ (i.1 = j.1 - 1 ∧ k - i.1 = k - j.1 + 1) := by
          intro h
          have hj_pos : 0 < j.1 := by
            by_contra h0
            have hj0 : j.1 = 0 := by omega
            omega
          omega
        rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2]
        simp
  · push Not at hm
    have hsum0 :
        (∑ x : Fin (k + 1),
          ⟪toHilbert (ket m),
            toHilbert ((hoppingMatrix k x j : ℂ) • dimerBasisKet k x)⟫_ℂ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [map_smul, inner_smul_right, dimerBasisKet, dimerKet, toHilbert_ket, toHilbert_ket,
        inner_ketHilbert]
      have hne : m ≠ dimerIndex x.1 (k - x.1) := (hm x).symm
      simp [hne]
    rw [hsum0, map_smul, map_smul, inner_smul_right, inner_smul_right]
    have hterm1 :
        ((Real.sqrt (((j.1 : ℝ) + 1) * ((k : ℝ) - (j.1 : ℝ))) : ℝ) : ℂ) *
          ⟪toHilbert (ket m), toHilbert (dimerKet (j.1 + 1) (k - j.1 - 1))⟫_ℂ = 0 := by
      by_cases hlt : j.1 < k
      · have hne : m ≠ dimerIndex (j.1 + 1) (k - j.1 - 1) := by
          have hsub : k - j.1 - 1 = k - (j.1 + 1) := by omega
          rw [hsub]
          exact (hm ⟨j.1 + 1, by omega⟩).symm
        simp [dimerKet, hne]
      · have heq : j.1 = k := by omega
        simp [heq]
    have hterm2 :
        ((Real.sqrt ((j.1 : ℝ) * ((k : ℝ) - (j.1 : ℝ) + 1)) : ℝ) : ℂ) *
          ⟪toHilbert (ket m), toHilbert (dimerKet (j.1 - 1) (k - j.1 + 1))⟫_ℂ = 0 := by
      by_cases hpos : 0 < j.1
      · have hne : m ≠ dimerIndex (j.1 - 1) (k - j.1 + 1) := by
          have hsub : k - j.1 + 1 = k - (j.1 - 1) := by omega
          rw [hsub]
          exact (hm ⟨j.1 - 1, by omega⟩).symm
        simp [dimerKet, hne]
      · have heq : j.1 = 0 := by omega
        simp [heq]
    rw [hterm1, hterm2, add_zero]

/-- The matrix elements of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$ in the distinguished basis
$\{|2^\alpha 3^{k-\alpha}\rangle\}_{\alpha=0}^k$ are given by `hoppingMatrix k`. -/
theorem inner_dimerBasisKet_hoppingH (k : ℕ) (i j : Fin (k + 1)) :
    ⟪toHilbert (dimerBasisKet k i), toHilbert (hoppingH (dimerBasisKet k j))⟫_ℂ =
      (hoppingMatrix k i j : ℂ) := by
  rw [hoppingH_dimerBasisKet_eq_sum, map_sum, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_right, inner_dimerBasisKet]
    simp
  · intro x _ hxi
    rw [map_smul, inner_smul_right, inner_dimerBasisKet]
    simp [hxi.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Any vector in $\mathbb{H}^{\odot k}$ expands in the orthonormal basis
$\{|2^\alpha 3^{k-\alpha}\rangle\}_{\alpha=0}^k$ via inner products. -/
theorem mem_dimerSubspace_eq_sum_dimerBasisKet (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k) :
    v = ∑ i : Fin (k + 1), ⟪toHilbert (dimerBasisKet k i), toHilbert v⟫_ℂ • dimerBasisKet k i := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    symm
    rw [Finset.sum_eq_single j]
    · rw [inner_dimerBasisKet]; simp
    · intro i _ hij
      rw [inner_dimerBasisKet]
      simp [hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, inner_add_right, add_smul]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_right, smul_smul]

/-- Outer-product representation of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$ on any
$v \in \mathbb{H}^{\odot k}$. -/
theorem hoppingH_eq_sum_outer (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k) :
    hoppingH v =
      ∑ α : Fin (k + 1),
        ⟪toHilbert (dimerBasisKet k α), toHilbert v⟫_ℂ •
          (((Real.sqrt (((k : ℝ) - (α.1 : ℝ)) * ((α.1 : ℝ) + 1)) : ℝ) : ℂ) •
              dimerKet (α.1 + 1) (k - α.1 - 1) +
            ((Real.sqrt ((α.1 : ℝ) * ((k : ℝ) - (α.1 : ℝ) + 1)) : ℝ) : ℂ) •
              dimerKet (α.1 - 1) (k - α.1 + 1)) := by
  conv_lhs => rw [mem_dimerSubspace_eq_sum_dimerBasisKet k hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, dimerBasisKet_def, hoppingH_dimerKet k α.1 (Nat.le_of_lt_succ α.2), mul_comm]

end Papers.arxiv_2605_04598
