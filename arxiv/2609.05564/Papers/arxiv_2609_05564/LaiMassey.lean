module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, Daniel Panario, Qiang Wang, "Constructions of complete permutations over
   $\mathbb{F}_q^n$", arXiv:2609.05564 (v1), https://arxiv.org/abs/2609.05564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2609_05564.Basic

/-!
# The Lai--Massey Cryptographic Scheme with Complete Permutations

This module formalizes Section 4.2 (and Figures 1–2) of Hasan, Kaur, Kumar, Panario, and Wang
(`arXiv:2609.05564v1`), analyzing the $r$-round Lai--Massey block-cipher structure built from
complete permutations $\Psi(X) = M(X + \psi(AX))$ over $\mathbb{F}_q^n$:

1. **Single Lai--Massey round (`laiMasseyRoundAdd`, `laiMasseyRoundSub`)**:
   - The boxed round formula $\mathcal{R}_{K_i}(L, R) = (\Psi(L + F_{K_i}(L + R)),\;
     R + F_{K_i}(L + R))$ and the circuit diagram with subtraction
     gate $\Delta_i = L_{i-1} - R_{i-1}$, which coincide in characteristic $2$.
2. **Invertibility without invertible round functions (`bijective_laiMasseyRoundSub`,
   `bijective_laiMasseyRoundAdd_charTwo`, `bijective_laiMasseyCipherSub`,
   `bijective_laiMasseyCipherAdd_charTwo`)**:
   - Whenever $\Psi$ is bijective (in particular, whenever $\Psi$ is a complete permutation),
     each subtraction round $\mathcal{R}^-_{K_i}$ and the $r$-round composition are permutations
     of $\mathbb{F}_q^n \times \mathbb{F}_q^n$ for arbitrary (not necessarily invertible) keyed
     round functions $F_{K_1}, \dots, F_{K_r}$. Over odd-characteristic fields, the additive
     boxed formula need not be bijective (`laiMasseyRoundAdd_not_bijective_zmod3`).
3. **Elimination of probability-1 symmetric differentials
   (`laiMasseyRoundSub_diff_ne_of_injective_sub`,
   `laiMasseyRoundAdd_diff_ne_of_isCompletePermutation_charTwo`)**:
   - When $X \mapsto \Psi(X) - X$ is injective (in particular, when $\Psi$ is a complete
     permutation in characteristic $2$), no nonzero equal-half difference $(\delta, \delta)$
     ($\delta \neq 0$) preserves the half-difference $L - R$ across a round.

## Main declarations

- `Papers.arxiv_2609_05564.psiTransform`, `Papers.arxiv_2609_05564.psiTransform_def`,
  `Papers.arxiv_2609_05564.psiTransform_apply`: the transformation
  $\Psi(X) = M(X + \psi(AX))$.
- `Papers.arxiv_2609_05564.laiMasseyRoundAdd`, `Papers.arxiv_2609_05564.laiMasseyRoundSub`,
  `Papers.arxiv_2609_05564.laiMasseyCipherAdd`, `Papers.arxiv_2609_05564.laiMasseyCipherSub`:
  single-round and $r$-round Lai--Massey encryption maps and their unfolding lemmas.
- `Papers.arxiv_2609_05564.bijective_laiMasseyRoundSub`,
  `Papers.arxiv_2609_05564.bijective_laiMasseyRoundAdd_charTwo`,
  `Papers.arxiv_2609_05564.bijective_laiMasseyCipherSub`,
  `Papers.arxiv_2609_05564.bijective_laiMasseyCipherAdd_charTwo`: round and multi-round
  bijectivity theorems.
- `Papers.arxiv_2609_05564.laiMasseyRoundAdd_not_bijective_zmod3`: counterexample over
  $\mathbb{F}_3^2$ showing the boxed additive round formula need not be bijective in odd
  characteristic.
- `Papers.arxiv_2609_05564.laiMasseyRoundSub_diff_ne_of_injective_sub`,
  `Papers.arxiv_2609_05564.laiMasseyRoundAdd_diff_ne_of_isCompletePermutation_charTwo`:
  non-invariance of nonzero symmetric differentials under complete permutations.

## Source correspondence

- `FinalVersion.tex` (`\label{S4}`, Subsection 4.2):
  - Boxed single-round definition (lines 784–802): `psiTransform`, `laiMasseyRoundAdd`,
    `laiMasseyRoundAdd_not_bijective_zmod3`.
  - Figure 1 (`\label{fig:enc-round}`, lines 803–839): `laiMasseyRoundSub`,
    `laiMasseyRoundAdd_eq_sub_charTwo`, `bijective_laiMasseyRoundSub`,
    `bijective_laiMasseyRoundAdd_charTwo`.
  - Figure 2 ($r$-round cipher, lines 841–872): `laiMasseyCipherAdd`, `laiMasseyCipherSub`,
    `bijective_laiMasseyCipherSub`, `bijective_laiMasseyCipherAdd_charTwo`.
  - Cryptographic differential rationale (`\cite{V}`, `\cite{LLG}`, `\cite{AC}`, lines 156 &
    772): `laiMasseyRoundSub_diff_ne_of_injective_sub`,
    `laiMasseyRoundAdd_diff_ne_of_isCompletePermutation_charTwo`.

## Formalization Notes

- Section 4.2 (`FinalVersion.tex`, lines 785, 793–801) writes $\Delta_i = L_{i-1} + R_{i-1}$ in
  the boxed round formula over general $\mathbb{F}_q$, whereas Figure 1 (`\label{fig:enc-round}`,
  line 815) uses $\Delta_i = L_{i-1} - R_{i-1}$. Over odd-characteristic fields the additive
  formula is not in general bijective (`laiMasseyRoundAdd_not_bijective_zmod3`); see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2609_05564

section LaiMassey

variable {K : Type*} [Field K] {m n : ℕ}

/-- The transformation $\Psi(X) = M(X + \psi(AX))$ on $K^n$ determined by $M \in K^{n \times n}$,
$A \in K^{m \times n}$, and $\psi : K^m \to K^n$. -/
def psiTransform (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (X : Fin n → K) : Fin n → K :=
  M.mulVec (X + ψ (A.mulVec X))

/-- Definitional unfolding of `psiTransform`. -/
theorem psiTransform_def (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (X : Fin n → K) :
    psiTransform M A ψ X = M.mulVec (X + ψ (A.mulVec X)) :=
  rfl

/-- Evaluation simp lemma for `psiTransform`. -/
@[simp, grind =]
theorem psiTransform_apply (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (X : Fin n → K) :
    psiTransform M A ψ X = M.mulVec (X + ψ (A.mulVec X)) :=
  rfl

/-- One Lai--Massey encryption round with additive difference $\Delta_i = L_{i-1} + R_{i-1}$:
$\mathcal{R}_{K_i}(L, R) = (\Psi(L + F_{K_i}(L + R)),\; R + F_{K_i}(L + R))$. -/
def laiMasseyRoundAdd (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (F : (Fin n → K) → (Fin n → K))
    (P : (Fin n → K) × (Fin n → K)) : (Fin n → K) × (Fin n → K) :=
  let T := F (P.1 + P.2)
  (psiTransform M A ψ (P.1 + T), P.2 + T)

/-- Definitional unfolding of `laiMasseyRoundAdd`. -/
theorem laiMasseyRoundAdd_def (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (F : (Fin n → K) → (Fin n → K))
    (P : (Fin n → K) × (Fin n → K)) :
    laiMasseyRoundAdd M A ψ F P =
      (psiTransform M A ψ (P.1 + F (P.1 + P.2)), P.2 + F (P.1 + P.2)) :=
  rfl

/-- Evaluation simp lemma for `laiMasseyRoundAdd`. -/
@[simp, grind =]
theorem laiMasseyRoundAdd_apply (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (F : (Fin n → K) → (Fin n → K))
    (L R : Fin n → K) :
    laiMasseyRoundAdd M A ψ F (L, R) =
      (psiTransform M A ψ (L + F (L + R)), R + F (L + R)) :=
  rfl

/-- One Lai--Massey encryption round following the subtraction gate $\Delta_i = L_{i-1} - R_{i-1}$
of Figure 1:
$\mathcal{R}^-_{K_i}(L, R) = (\Psi(L + F_{K_i}(L - R)),\; R + F_{K_i}(L - R))$. -/
def laiMasseyRoundSub (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (F : (Fin n → K) → (Fin n → K))
    (P : (Fin n → K) × (Fin n → K)) : (Fin n → K) × (Fin n → K) :=
  let T := F (P.1 - P.2)
  (psiTransform M A ψ (P.1 + T), P.2 + T)

/-- Definitional unfolding of `laiMasseyRoundSub`. -/
theorem laiMasseyRoundSub_def (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (F : (Fin n → K) → (Fin n → K))
    (P : (Fin n → K) × (Fin n → K)) :
    laiMasseyRoundSub M A ψ F P =
      (psiTransform M A ψ (P.1 + F (P.1 - P.2)), P.2 + F (P.1 - P.2)) :=
  rfl

/-- Evaluation simp lemma for `laiMasseyRoundSub`. -/
@[simp, grind =]
theorem laiMasseyRoundSub_apply (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (F : (Fin n → K) → (Fin n → K))
    (L R : Fin n → K) :
    laiMasseyRoundSub M A ψ F (L, R) =
      (psiTransform M A ψ (L + F (L - R)), R + F (L - R)) :=
  rfl

/-- The $r$-round Lai--Massey encryption transformation $\mathcal{R}_{K_r} \circ \cdots \circ
\mathcal{R}_{K_1}$ using additive differences $\Delta_i = L_{i-1} + R_{i-1}$. -/
def laiMasseyCipherAdd (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) {r : ℕ} (F : Fin r → (Fin n → K) → (Fin n → K))
    (P : (Fin n → K) × (Fin n → K)) : (Fin n → K) × (Fin n → K) :=
  (List.ofFn F).foldl (fun acc Fi ↦ laiMasseyRoundAdd M A ψ Fi acc) P

/-- Definitional unfolding of `laiMasseyCipherAdd`. -/
theorem laiMasseyCipherAdd_def (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) {r : ℕ} (F : Fin r → (Fin n → K) → (Fin n → K))
    (P : (Fin n → K) × (Fin n → K)) :
    laiMasseyCipherAdd M A ψ F P =
      (List.ofFn F).foldl (fun acc Fi ↦ laiMasseyRoundAdd M A ψ Fi acc) P :=
  rfl

/-- The $r$-round Lai--Massey encryption transformation $\mathcal{R}^-_{K_r} \circ \cdots \circ
\mathcal{R}^-_{K_1}$ using subtraction differences $\Delta_i = L_{i-1} - R_{i-1}$. -/
def laiMasseyCipherSub (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) {r : ℕ} (F : Fin r → (Fin n → K) → (Fin n → K))
    (P : (Fin n → K) × (Fin n → K)) : (Fin n → K) × (Fin n → K) :=
  (List.ofFn F).foldl (fun acc Fi ↦ laiMasseyRoundSub M A ψ Fi acc) P

/-- Definitional unfolding of `laiMasseyCipherSub`. -/
theorem laiMasseyCipherSub_def (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) {r : ℕ} (F : Fin r → (Fin n → K) → (Fin n → K))
    (P : (Fin n → K) × (Fin n → K)) :
    laiMasseyCipherSub M A ψ F P =
      (List.ofFn F).foldl (fun acc Fi ↦ laiMasseyRoundSub M A ψ Fi acc) P :=
  rfl

private lemma neg_vec_charTwo [CharP K 2] (v : Fin n → K) : -v = v :=
  funext fun i ↦ CharTwo.neg_eq (v i)

/-- Over a field of characteristic $2$, the additive and subtractive Lai--Massey rounds are
identical. -/
theorem laiMasseyRoundAdd_eq_sub_charTwo [CharP K 2]
    (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) (F : (Fin n → K) → (Fin n → K)) :
    laiMasseyRoundAdd M A ψ F = laiMasseyRoundSub M A ψ F := by
  funext ⟨L, R⟩
  simp only [laiMasseyRoundAdd_apply, laiMasseyRoundSub_apply, sub_eq_add_neg, neg_vec_charTwo]

/-- Over a field of characteristic $2$, the $r$-round additive and subtractive Lai--Massey
ciphers coincide. -/
theorem laiMasseyCipherAdd_eq_sub_charTwo [CharP K 2]
    (M : Matrix (Fin n) (Fin n) K) (A : Matrix (Fin m) (Fin n) K)
    (ψ : (Fin m → K) → (Fin n → K)) {r : ℕ} (F : Fin r → (Fin n → K) → (Fin n → K)) :
    laiMasseyCipherAdd M A ψ F = laiMasseyCipherSub M A ψ F := by
  funext P
  simp only [laiMasseyCipherAdd_def, laiMasseyCipherSub_def, laiMasseyRoundAdd_eq_sub_charTwo]

/-- Whenever $\Psi(X) = M(X + \psi(AX))$ is bijective (in particular, when $\Psi$ is a complete
permutation), a single Lai--Massey round $\mathcal{R}^-_{K_i}$ is bijective on $K^n \times K^n$
for any keyed round function $F_{K_i} : K^n \to K^n$ (not assumed invertible). -/
theorem bijective_laiMasseyRoundSub {M : Matrix (Fin n) (Fin n) K}
    {A : Matrix (Fin m) (Fin n) K} {ψ : (Fin m → K) → (Fin n → K)}
    (hΨ : Function.Bijective (psiTransform M A ψ)) (F : (Fin n → K) → (Fin n → K)) :
    Function.Bijective (laiMasseyRoundSub M A ψ F) := by
  let eΨ : (Fin n → K) ≃ (Fin n → K) := Equiv.ofBijective (psiTransform M A ψ) hΨ
  refine Function.bijective_iff_has_inverse.mpr ⟨fun ⟨L', R'⟩ ↦ ?_, ?_, ?_⟩
  · let U := eΨ.symm L'
    let T := F (U - R')
    exact (U - T, R' - T)
  · rintro ⟨L, R⟩
    dsimp only [laiMasseyRoundSub]
    have hU : eΨ.symm (psiTransform M A ψ (L + F (L - R))) = L + F (L - R) :=
      eΨ.symm_apply_apply (L + F (L - R))
    rw [hU]
    ext i <;> simp
  · rintro ⟨L', R'⟩
    dsimp only [laiMasseyRoundSub]
    have hdiff : (eΨ.symm L' - F (eΨ.symm L' - R')) - (R' - F (eΨ.symm L' - R')) =
        eΨ.symm L' - R' := by
      abel
    have hL : eΨ.symm L' - F (eΨ.symm L' - R') + F (eΨ.symm L' - R') = eΨ.symm L' :=
      sub_add_cancel _ _
    have hR : R' - F (eΨ.symm L' - R') + F (eΨ.symm L' - R') = R' :=
      sub_add_cancel _ _
    rw [hdiff, hL, hR]
    exact Prod.ext (eΨ.apply_symm_apply L') rfl

/-- Over a field of characteristic $2$, whenever $\Psi(X) = M(X + \psi(AX))$ is bijective (in
particular, a complete permutation), the boxed Lai--Massey round $\mathcal{R}_{K_i}$ is bijective
on $K^n \times K^n$ for any round function $F_{K_i}$. -/
theorem bijective_laiMasseyRoundAdd_charTwo [CharP K 2]
    {M : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    {ψ : (Fin m → K) → (Fin n → K)} (hΨ : Function.Bijective (psiTransform M A ψ))
    (F : (Fin n → K) → (Fin n → K)) :
    Function.Bijective (laiMasseyRoundAdd M A ψ F) := by
  rw [laiMasseyRoundAdd_eq_sub_charTwo]
  exact bijective_laiMasseyRoundSub hΨ F

/-- The $r$-round Lai--Massey cipher $\mathcal{R}^-_{K_r} \circ \cdots \circ \mathcal{R}^-_{K_1}$
is bijective on $K^n \times K^n$ for any sequence of round functions $F_{K_1}, \dots, F_{K_r}$
whenever $\Psi$ is bijective. -/
theorem bijective_laiMasseyCipherSub {M : Matrix (Fin n) (Fin n) K}
    {A : Matrix (Fin m) (Fin n) K} {ψ : (Fin m → K) → (Fin n → K)}
    (hΨ : Function.Bijective (psiTransform M A ψ)) {r : ℕ}
    (F : Fin r → (Fin n → K) → (Fin n → K)) :
    Function.Bijective (laiMasseyCipherSub M A ψ F) := by
  have hfold : ∀ (l : List ((Fin n → K) → (Fin n → K))),
      Function.Bijective (fun P ↦ l.foldl (fun acc Fi ↦ laiMasseyRoundSub M A ψ Fi acc) P) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact Function.bijective_id
    | append_singleton l Fi ih =>
      have heq :
          (fun P ↦ (l ++ [Fi]).foldl (fun acc Gj ↦ laiMasseyRoundSub M A ψ Gj acc) P) =
          laiMasseyRoundSub M A ψ Fi ∘
            (fun P ↦ l.foldl (fun acc Gj ↦ laiMasseyRoundSub M A ψ Gj acc) P) := by
        funext P
        simp
      rw [heq]
      exact (bijective_laiMasseyRoundSub hΨ Fi).comp ih
  exact hfold (List.ofFn F)

/-- Over a field of characteristic $2$, the $r$-round Lai--Massey cipher $\mathcal{R}_{K_r} \circ
\cdots \circ \mathcal{R}_{K_1}$ is bijective on $K^n \times K^n$ for any sequence of round
functions $F_{K_1}, \dots, F_{K_r}$ whenever $\Psi$ is bijective. -/
theorem bijective_laiMasseyCipherAdd_charTwo [CharP K 2]
    {M : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    {ψ : (Fin m → K) → (Fin n → K)} (hΨ : Function.Bijective (psiTransform M A ψ)) {r : ℕ}
    (F : Fin r → (Fin n → K) → (Fin n → K)) :
    Function.Bijective (laiMasseyCipherAdd M A ψ F) := by
  rw [laiMasseyCipherAdd_eq_sub_charTwo]
  exact bijective_laiMasseyCipherSub hΨ F

/-- Counterexample over $\mathbb{F}_3^2$ ($n = 2$, $m = 1$, $M = \mathbf{I}_2$,
$A = [1 \;\; 0]$, $\psi = 0$, $F = \mathrm{id}$): $\Psi(X) = X$ is a complete permutation over
$\mathbb{F}_3^2$ satisfying all standing hypotheses, yet the additive boxed round formula
$\mathcal{R}_{K_i}(L, R) = (\Psi(L + F(L + R)),\; R + F(L + R))$ (`FinalVersion.tex` lines
785, 793--801) is not bijective because both $(0, 0)$ and $((1, 0), (1, 0))$ map to $(0, 0)$. -/
theorem laiMasseyRoundAdd_not_bijective_zmod3 :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
    let A : Matrix (Fin 1) (Fin 2) (ZMod 3) := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
    let ψ : (Fin 1 → ZMod 3) → (Fin 2 → ZMod 3) := fun _ ↦ 0
    IsUnit M ∧ A.rank = 1 ∧ IsCompletePermutation (psiTransform M A ψ) ∧
      ¬ Function.Bijective (laiMasseyRoundAdd M A ψ id) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
  let A : Matrix (Fin 1) (Fin 2) (ZMod 3) := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
  let ψ : (Fin 1 → ZMod 3) → (Fin 2 → ZMod 3) := fun _ ↦ 0
  have hΨ_eq : psiTransform M A ψ = id := by
    funext X
    simp [M, ψ]
  have hcp : IsCompletePermutation (psiTransform M A ψ) := by
    rw [hΨ_eq, isCompletePermutation_iff]
    refine ⟨Function.bijective_id, Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ (2 : ZMod 3) • y,
      fun x ↦ ?_, fun y ↦ ?_⟩⟩
    · ext i; dsimp only [Pi.smul_apply, smul_eq_mul, id_eq]
      calc
        (2 : ZMod 3) * (x i + x i) = (4 : ZMod 3) * x i := by ring
        _ = 1 * x i := by rw [show (4 : ZMod 3) = 1 from rfl]
        _ = x i := one_mul _
    · ext i; dsimp only [Pi.smul_apply, smul_eq_mul, id_eq]
      calc
        (2 : ZMod 3) * y i + (2 : ZMod 3) * y i = (4 : ZMod 3) * y i := by ring
        _ = 1 * y i := by rw [show (4 : ZMod 3) = 1 from rfl]
        _ = y i := one_mul _
  have hA_rank : A.rank = 1 := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card]
    · simp
    · rw [linearIndependent_unique_iff]
      intro h0
      have h1 := congrFun h0 0
      simp [A] at h1
  refine ⟨isUnit_one, hA_rank, hcp, fun hbij ↦ ?_⟩
  let u : Fin 2 → ZMod 3 := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  have hcol : laiMasseyRoundAdd M A ψ id (u, u) = laiMasseyRoundAdd M A ψ id (0, 0) := by
    simp only [laiMasseyRoundAdd_apply, hΨ_eq, id_eq, add_zero]
    have h3 : u + (u + u) = 0 := by
      ext i; fin_cases i <;> rfl
    exact Prod.ext h3 h3
  have heq : (u, u) = (0, 0) := hbij.1 hcol
  have hu0 : u 0 = 0 := congrFun (congrArg Prod.fst heq) 0
  simp [u] at hu0

/-- When $X \mapsto \Psi(X) - X$ is injective, any nonzero symmetric input differential
$(\delta, \delta)$ ($\delta \neq 0$) strictly changes the half-difference $L - R$ on every input
$(L, R)$, preventing probability-$1$ propagation of equal-half differentials. -/
theorem laiMasseyRoundSub_diff_ne_of_injective_sub
    {M : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    {ψ : (Fin m → K) → (Fin n → K)}
    (horth : Function.Injective (fun X ↦ psiTransform M A ψ X - X))
    (F : (Fin n → K) → (Fin n → K))
    (L R δ : Fin n → K) (hδ : δ ≠ 0) :
    let P₁ := laiMasseyRoundSub M A ψ F (L + δ, R + δ)
    let P₀ := laiMasseyRoundSub M A ψ F (L, R)
    P₁.1 - P₁.2 ≠ P₀.1 - P₀.2 := by
  dsimp only [laiMasseyRoundSub]
  have hΔ : (L + δ) - (R + δ) = L - R := by abel
  rw [hΔ]
  let U := L + F (L - R)
  have hUδ : L + δ + F (L - R) = U + δ := by
    dsimp only [U]
    abel
  rw [hUδ]
  intro heq
  have horth_eq : psiTransform M A ψ (U + δ) - (U + δ) = psiTransform M A ψ U - U := by
    calc
      psiTransform M A ψ (U + δ) - (U + δ)
        = (psiTransform M A ψ (U + δ) - (R + δ + F (L - R))) - (L - R) := by
          dsimp only [U]
          abel
      _ = (psiTransform M A ψ U - (R + F (L - R))) - (L - R) := by rw [heq]
      _ = psiTransform M A ψ U - U := by
          dsimp only [U]
          abel
  have hU_eq : U + δ = U := horth horth_eq
  exact hδ (by simpa using hU_eq)

/-- Over a field of characteristic $2$, if $\Psi(X) = M(X + \psi(AX))$ is a complete permutation,
no nonzero symmetric input differential $(\delta, \delta)$ ($\delta \neq 0$) preserves the
half-sum $L + R$ across a Lai--Massey round. -/
theorem laiMasseyRoundAdd_diff_ne_of_isCompletePermutation_charTwo [CharP K 2]
    {M : Matrix (Fin n) (Fin n) K} {A : Matrix (Fin m) (Fin n) K}
    {ψ : (Fin m → K) → (Fin n → K)}
    (hΨ : IsCompletePermutation (psiTransform M A ψ))
    (F : (Fin n → K) → (Fin n → K))
    (L R δ : Fin n → K) (hδ : δ ≠ 0) :
    let P₁ := laiMasseyRoundAdd M A ψ F (L + δ, R + δ)
    let P₀ := laiMasseyRoundAdd M A ψ F (L, R)
    P₁.1 + P₁.2 ≠ P₀.1 + P₀.2 := by
  have horth : Function.Injective (fun X ↦ psiTransform M A ψ X - X) := by
    have heq : (fun X ↦ psiTransform M A ψ X - X) = (fun X ↦ psiTransform M A ψ X + X) := by
      funext X
      rw [sub_eq_add_neg, neg_vec_charTwo]
    rw [heq]
    exact hΨ.2.1
  have hne := laiMasseyRoundSub_diff_ne_of_injective_sub horth F L R δ hδ
  simpa only [laiMasseyRoundAdd_eq_sub_charTwo, sub_eq_add_neg, neg_vec_charTwo] using hne

end LaiMassey

end Papers.arxiv_2609_05564
