module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15285.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# CP-to-Waring Expansion, TODD Rank-1 Updates, and `QFT₄` Mixed-Degree Cancellation

Formalization of the CP-to-Waring bound (`main.tex` §3, §8 Eq. `eq:cp-to-waring`),
TODD signature-preserving rank-1 updates and row cancellations (`main.tex` §8), and
mixed-degree `T`/`CS` cancellation (`main.tex` Appendix C) from
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`).

## Main definitions

* `Papers.arxiv_2602_15285.sevenSetMatrix`: the `7 × n` gate synthesis matrix formed from
  the seven-set `{u, v, w, u + v, u + w, v + w, u + v + w}` of a rank-1 CP term.

## Main results

* `Papers.arxiv_2602_15285.sigTensor_sevenSetMatrix`: the signature tensor of
  `sevenSetMatrix u v w` equals `tripleWedge u v w` identically.
* `Papers.arxiv_2602_15285.waringRank_le_seven_mul_cpRank`: `r_w(S) ≤ 7 r_cp(S)`.
* `Papers.arxiv_2602_15285.sigTensor_add_rankOne`,
  `Papers.arxiv_2602_15285.sigTensor_todd_update_eq`,
  `Papers.arxiv_2602_15285.hasWaringRank_remove_zero_row`,
  `Papers.arxiv_2602_15285.hasWaringRank_remove_dup_rows`: TODD update preservation
  and row cancellation.
* `Papers.arxiv_2602_15285.qft4_linear_xor_cancels_cs`: mixed-degree `T`/`CS`
  cancellation up to diagonal Clifford `CZ`.
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Matrix

/-! ### Seven-Set CP-to-Waring Expansion and `r_w ≤ 7 r_cp` (`main.tex` §3, §8) -/

/-- The `7 × n` gate synthesis matrix formed from the seven-set
`{u, v, w, u + v, u + w, v + w, u + v + w}` of a rank-1 CP term
(`main.tex` Eq. `eq:cp-to-waring`). -/
def sevenSetMatrix {n : ℕ} (u v w : Fin n → ZMod 2) : Matrix (Fin 7) (Fin n) (ZMod 2) :=
  Matrix.of fun q i ↦
    match q with
    | ⟨0, _⟩ => u i
    | ⟨1, _⟩ => v i
    | ⟨2, _⟩ => w i
    | ⟨3, _⟩ => u i + v i
    | ⟨4, _⟩ => u i + w i
    | ⟨5, _⟩ => v i + w i
    | ⟨6, _⟩ => u i + v i + w i

/-- Expanding a single CP term `(u, v, w)` into its seven-set yields a Waring decomposition
whose signature tensor is identically `u ∧ v ∧ w`, with zero linear and quadratic parts
(`main.tex` §3, §8 Eq. `eq:cp-to-waring`). -/
theorem sigTensor_sevenSetMatrix {n : ℕ} (u v w : Fin n → ZMod 2) :
    sigTensor (sevenSetMatrix u v w) = tripleWedge u v w := by
  funext i j k
  rw [sigTensor_apply, tripleWedge_apply, Fin.sum_univ_seven]
  simp only [sevenSetMatrix, Matrix.of_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination
    (2 * u i * u j * u k + 2 * v i * v j * v k + 2 * w i * w j * w k +
      u i * u j * v k + u i * v j * u k + v i * u j * u k +
      u i * v j * v k + v i * u j * v k + v i * v j * u k +
      u i * u j * w k + u i * w j * u k + w i * u j * u k +
      u i * w j * w k + w i * u j * w k + w i * w j * u k +
      v i * v j * w k + v i * w j * v k + w i * v j * v k +
      v i * w j * w k + w i * v j * w k + w i * w j * v k) * h2

/-- Every rank-`r` skew-symmetric CP decomposition expands into a Waring decomposition of
rank at most `7 * r` (`main.tex` §3, §8). -/
theorem hasWaringRank_seven_mul_of_hasCPRank {n r : ℕ}
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (h : HasCPRank r S) :
    HasWaringRank (7 * r) S := by
  rw [hasCPRank_iff] at h
  rcases h with ⟨⟨terms, hsum⟩, hlen⟩
  have h7 : HasWaringRank (7 * terms.length) S := by
    rw [hasWaringRank_iff]
    let e : Fin terms.length × Fin 7 ≃ Fin (7 * terms.length) :=
      (Equiv.prodComm _ _).trans finProdFinEquiv
    let A : Matrix (Fin (7 * terms.length)) (Fin n) (ZMod 2) :=
      Matrix.of fun idx i ↦
        let p := e.symm idx
        sevenSetMatrix (terms[p.1.val]'p.1.isLt).u (terms[p.1.val]'p.1.isLt).v
          (terms[p.1.val]'p.1.isLt).w p.2 i
    refine ⟨A, ?_⟩
    funext i j k
    rw [sigTensor_apply, ← hsum]
    have hsum_eq : (∑ idx : Fin (7 * terms.length), A idx i * A idx j * A idx k) =
        ∑ p : Fin terms.length × Fin 7,
          sevenSetMatrix (terms[p.1.val]'p.1.isLt).u (terms[p.1.val]'p.1.isLt).v
            (terms[p.1.val]'p.1.isLt).w p.2 i *
          sevenSetMatrix (terms[p.1.val]'p.1.isLt).u (terms[p.1.val]'p.1.isLt).v
            (terms[p.1.val]'p.1.isLt).w p.2 j *
          sevenSetMatrix (terms[p.1.val]'p.1.isLt).u (terms[p.1.val]'p.1.isLt).v
            (terms[p.1.val]'p.1.isLt).w p.2 k :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [hsum_eq, Fintype.sum_prod_type]
    have hinner : ∀ q : Fin terms.length,
        (∑ m : Fin 7,
          sevenSetMatrix (terms[q.val]'q.isLt).u (terms[q.val]'q.isLt).v
            (terms[q.val]'q.isLt).w m i *
          sevenSetMatrix (terms[q.val]'q.isLt).u (terms[q.val]'q.isLt).v
            (terms[q.val]'q.isLt).w m j *
          sevenSetMatrix (terms[q.val]'q.isLt).u (terms[q.val]'q.isLt).v
            (terms[q.val]'q.isLt).w m k) =
        (terms[q.val]'q.isLt).toTripleWedge i j k := fun q ↦ by
      rw [← sigTensor_apply, sigTensor_sevenSetMatrix, CPTerm.toTripleWedge_eq]
    simp_rw [hinner]
    have hlist : (List.map CPTerm.toTripleWedge terms).sum =
        ∑ q : Fin terms.length, (terms[q.val]'q.isLt).toTripleWedge := by
      rw [← Fin.sum_univ_getElem (l := terms.map CPTerm.toTripleWedge)]
      exact Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun q ↦ by
        simp [List.getElem_map]
    rw [hlist]
    simp [Finset.sum_apply]
  exact h7.mono (Nat.mul_le_mul_left 7 hlen)

/-- The Waring rank of any tensor admitting a CP decomposition satisfies `r_w(S) ≤ 7 r_cp(S)`
(`main.tex` §3, §8). -/
theorem waringRank_le_seven_mul_cpRank {n : ℕ}
    {S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)} (h : ∃ r, HasCPRank r S) :
    waringRank S ≤ 7 * cpRank S :=
  waringRank_le_of_hasWaringRank (hasWaringRank_seven_mul_of_hasCPRank (hasCPRank_cpRank h))

/-! ### TODD Rank-1 Update and Row Cancellation (`main.tex` §8) -/

/-- Exact expansion of the signature tensor under the TODD rank-1 update `A ↦ A ⊕ y zᵀ`
(`main.tex` §8). -/
theorem sigTensor_add_rankOne {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (y : Fin r → ZMod 2) (z : Fin n → ZMod 2) (i j k : Fin n) :
    sigTensor (A + Matrix.of fun q t ↦ y q * z t) i j k =
      sigTensor A i j k +
      z i * (∑ q : Fin r, y q * A q j * A q k) +
      z j * (∑ q : Fin r, y q * A q i * A q k) +
      z k * (∑ q : Fin r, y q * A q i * A q j) +
      z i * z j * (∑ q : Fin r, y q * A q k) +
      z i * z k * (∑ q : Fin r, y q * A q j) +
      z j * z k * (∑ q : Fin r, y q * A q i) +
      z i * z j * z k * (∑ q : Fin r, y q) := by
  simp only [sigTensor_apply, Matrix.add_apply, Matrix.of_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hy2 : y q * y q = y q := zmod2_mul_self (y q)
  have hy3 : y q * y q * y q = y q := by rw [hy2, hy2]
  linear_combination (A q k * z i * z j + A q j * z i * z k + A q i * z j * z k) * hy2 +
    (z i * z j * z k) * hy3

/-- Sufficient linear-system condition ensuring that the TODD update `A ↦ A ⊕ y zᵀ` preserves
the signature tensor `sigTensor A` (`main.tex` §8). -/
theorem sigTensor_todd_update_eq {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (y : Fin r → ZMod 2) (z : Fin n → ZMod 2)
    (h0 : ∑ q : Fin r, y q = 0)
    (h1 : ∀ i : Fin n, ∑ q : Fin r, y q * A q i = 0)
    (h2 : ∀ i j : Fin n, ∑ q : Fin r, y q * A q i * A q j = 0) :
    sigTensor (A + Matrix.of fun q t ↦ y q * z t) = sigTensor A := by
  funext i j k
  rw [sigTensor_add_rankOne, h0, h1 i, h1 j, h1 k, h2 j k, h2 i k, h2 i j]
  ring

/-- Removing a zero row from a gate synthesis matrix preserves its signature tensor and reduces
the row count by 1 (`main.tex` §8). -/
theorem hasWaringRank_remove_zero_row {r n : ℕ} (A : Matrix (Fin (r + 1)) (Fin n) (ZMod 2))
    (q₀ : Fin (r + 1)) (hq₀ : ∀ i, A q₀ i = 0) :
    HasWaringRank r (sigTensor A) := by
  rw [hasWaringRank_iff]
  refine ⟨Matrix.of fun q i ↦ A (q₀.succAbove q) i, ?_⟩
  funext i j k
  simp only [sigTensor_apply, Matrix.of_apply]
  rw [Fin.sum_univ_succAbove _ q₀, hq₀ i, zero_mul, zero_mul, zero_add]

/-- Removing two identical rows from a gate synthesis matrix preserves its signature tensor and
reduces the row count by 2 over `𝔽₂` (`main.tex` §8). -/
theorem hasWaringRank_remove_dup_rows {r n : ℕ} (A : Matrix (Fin (r + 2)) (Fin n) (ZMod 2))
    (q₁ q₂ : Fin (r + 2)) (hne : q₁ ≠ q₂) (heq : ∀ i, A q₁ i = A q₂ i) :
    HasWaringRank r (sigTensor A) := by
  classical
  rw [hasWaringRank_iff]
  have hcard : Fintype.card { q : Fin (r + 2) // q ≠ q₁ ∧ q ≠ q₂ } = r := by
    have h1 : Fintype.card { q : Fin (r + 2) // q ≠ q₁ ∧ q ≠ q₂ } =
        ((Finset.univ.erase q₁).erase q₂).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr
        ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩⟩,
        fun x ↦ ⟨x.1, (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1,
          (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ q₁), Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin r ≃ { q : Fin (r + 2) // q ≠ q₁ ∧ q ≠ q₂ } :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Matrix.of fun q i ↦ A (e q).1 i, ?_⟩
  funext i j k
  simp only [sigTensor_apply, Matrix.of_apply]
  let f : Fin (r + 2) → ZMod 2 := fun q ↦ A q i * A q j * A q k
  have hsum_e : (∑ q : Fin r, f (e q).1) =
      ∑ q ∈ (Finset.univ.erase q₁).erase q₂, f q := by
    rw [Fintype.sum_equiv e _ (fun x : { q : Fin (r + 2) // q ≠ q₁ ∧ q ≠ q₂ } ↦ f x.1)
      (fun _ ↦ rfl)]
    rw [← Finset.sum_coe_sort ((Finset.univ.erase q₁).erase q₂)]
    refine Fintype.sum_equiv ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr
      ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩⟩,
      fun x ↦ ⟨x.1, (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1,
        (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
  change (∑ q : Fin r, f (e q).1) = ∑ q : Fin (r + 2), f q
  rw [hsum_e]
  have hmem2 : q₂ ∈ Finset.univ.erase q₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ q₂⟩
  have htot : (∑ q : Fin (r + 2), f q) =
      f q₁ + f q₂ + ∑ q ∈ (Finset.univ.erase q₁).erase q₂, f q := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ q₁),
      ← Finset.add_sum_erase (Finset.univ.erase q₁) f hmem2, add_assoc]
  have hpair : f q₁ + f q₂ = 0 := by
    have : f q₁ = f q₂ := by simp only [f, heq]
    rw [this, zmod2_add_self]
  rw [htot, hpair, zero_add]

/-! ### `QFT₄` Mixed-Degree `T`/`CS` Cancellation (`main.tex` App. C) -/

/-- Replacing a linear term `x_i` with `x_i ⊕ x_j` (together with `-x_j`) cancels a quadratic
`CS` term `2 x_i x_j` up to the diagonal Clifford `CZ_{ij}` term `4 x_i x_j`
(`main.tex` App. C). -/
theorem qft4_linear_xor_cancels_cs (a b : ZMod 2) :
    zmod2ToZMod8 a + 2 * zmod2ToZMod8 (a * b) =
      zmod2ToZMod8 (a + b) - zmod2ToZMod8 b + 4 * zmod2ToZMod8 (a * b) := by
  fin_cases a <;> fin_cases b <;> decide

end Papers.arxiv_2602_15285
