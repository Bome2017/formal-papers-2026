module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ModularSmithForm

/-!
# Coefficient Extraction and Smith Normal Form Rank Bound (Lemma 9)

This module recalls Lemma 9 (`lem:coeff_rank`, Section 2.3 "Linear Algebra") of Sidhant Saraogi,
*"Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector Families"*
(`arXiv:2608.27859v1`) from `PaperLib.LinearAlgebra.Matrix.ModularSmithForm`:

- **Coefficient extraction map $\tau_q$ (`prelims.tex` lines 84–88)**: `tauCoeff q b a` extracts the
  coefficient of $q^{b-1}$ modulo $q$ on $q^{b-1}\mathbb{Z}_{q^b}$, satisfying
  `natCast_pow_sub_one_dvd_iff_dvd_val`, `tauCoeff_mul_pow`, and
  `tauCoeff_ne_zero_of_dvd_of_ne_zero`.
- **Smith Normal Form over $\mathbb{Z}_{q^b}$ and Lemma 9 (`lem:coeff_rank`)**:
  `exists_smith_normal_form_zmod_pow`, `rank_tauCoeff_mul_le` (stated with the primary ideal
  membership condition `(q ^ (b - 1) : ZMod (q ^ b)) ∣ (X * Y) i j`), and
  `rank_tauCoeff_mul_le_of_dvd_val`.
-/

namespace Papers.arxiv_2608_27859

open scoped Matrix

universe u₁ u₂

public section

/-- Coefficient extraction map $\tau_q : \mathbb{Z}_{q^b} \to \mathbb{Z}_q$ (`prelims.tex` lines
84–88). -/
abbrev tauCoeff := ZMod.tauCoeff

/-- Predicate asserting that each row and column of a matrix has at most one nonzero entry. -/
abbrev IsSmithDiagonal := @Matrix.IsSmithDiagonal

/-- Equivalence between ring divisibility by $(q^{b-1} : \mathbb{Z}_{q^b})$ and natural-number
divisibility $q^{b-1} \mid a.\mathrm{val}$ when $q > 0$ and $b \ge 1$. -/
theorem natCast_pow_sub_one_dvd_iff_dvd_val {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a : ZMod (q ^ b)} :
    ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ a ↔ q ^ (b - 1) ∣ a.val :=
  ZMod.natCast_pow_sub_one_dvd_iff_dvd_val hq hb

/-- Formula $\tau_q(q^{b-1} c) = c \bmod q$ (`prelims.tex` line 86). -/
theorem tauCoeff_mul_pow {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) (c : ZMod (q ^ b)) :
    tauCoeff q b (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c) = ZMod.cast c :=
  ZMod.tauCoeff_mul_pow hq hb c

/-- If $a \in q^{b-1}\mathbb{Z}_{q^b}$ and $a \neq 0$ in $\mathbb{Z}_{q^b}$, then
$\tau_q(a) \neq 0$ in $\mathbb{F}_q$ (`main.tex` line 55). -/
theorem tauCoeff_ne_zero_of_dvd_of_ne_zero {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a : ZMod (q ^ b)} (hdvd : q ^ (b - 1) ∣ a.val) (ha : a ≠ 0) :
    tauCoeff q b a ≠ 0 :=
  ZMod.tauCoeff_ne_zero_of_dvd_of_ne_zero hq hb hdvd ha

/-- **Smith Normal Form over $\mathbb{Z}_{q^b}$ (`prelims.tex` lines 107–110)**: Every matrix
$X \in \mathbb{Z}_{q^b}^{M \times N}$ admits a decomposition $X = A D B$ where $A, B$ are
invertible and $D$ is diagonal with at most $|N|$ nonzero rows. -/
theorem exists_smith_normal_form_zmod_pow {q b : ℕ} (hq : q.Prime)
    {M : Type u₁} {N : Type u₂} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (X : Matrix M N (ZMod (q ^ b))) :
    ∃ (A : (Matrix M M (ZMod (q ^ b)))ˣ)
      (B : (Matrix N N (ZMod (q ^ b)))ˣ)
      (D : Matrix M N (ZMod (q ^ b)))
      (S : Finset M),
      S.card ≤ Fintype.card N ∧
      IsSmithDiagonal D ∧
      (∀ i ∉ S, ∀ j : N, D i j = 0) ∧
      X = A.val * D * B.val :=
  Matrix.exists_smith_normal_form_zmod_pow hq X

/-- **Lemma 9 (`lem:coeff_rank`, `prelims.tex` lines 89–131)**: Let $R = \mathbb{Z}_{q^b}$ where $q$
is a prime and $b \ge 1$. Let $X \in R^{M \times n}$ and $Y \in R^{n \times N}$. Suppose every
entry of $X Y$ lies in $q^{b-1} R$. Define $L \in \mathbb{F}_q^{M \times N}$ by
$L_{ij} = \tau_q((XY)_{ij})$. Then $\mathrm{rank}_{\mathbb{F}_q}(L) \le n$. -/
theorem rank_tauCoeff_mul_le {q b n : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    {M N : Type*} [Finite M] [Fintype N]
    (X : Matrix M (Fin n) (ZMod (q ^ b)))
    (Y : Matrix (Fin n) N (ZMod (q ^ b)))
    (hXY : ∀ (i : M) (j : N), ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ (X * Y) i j) :
    (Matrix.of fun (i : M) (j : N) ↦ tauCoeff q b ((X * Y) i j)).rank ≤ n :=
  Matrix.rank_tauCoeff_mul_le hq hb X Y hXY

/-- Corollary of Lemma 9 (`lem:coeff_rank`) formulated in terms of natural-number divisibility
$q^{b-1} \mid ((XY)_{ij}).\mathrm{val}$. -/
theorem rank_tauCoeff_mul_le_of_dvd_val {q b n : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    {M N : Type*} [Finite M] [Fintype N]
    (X : Matrix M (Fin n) (ZMod (q ^ b)))
    (Y : Matrix (Fin n) N (ZMod (q ^ b)))
    (hXY : ∀ (i : M) (j : N), q ^ (b - 1) ∣ ((X * Y) i j).val) :
    (Matrix.of fun (i : M) (j : N) ↦ tauCoeff q b ((X * Y) i j)).rank ≤ n :=
  Matrix.rank_tauCoeff_mul_le_of_dvd_val hq hb X Y hXY

end

end Papers.arxiv_2608_27859
