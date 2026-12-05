module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "Bridging
   the Gap Between PHE and FHE: A Performance and Trade-off Analysis of The Somewhat Homomorphic
   BGN Cryptosystem", arXiv:2607.28700, https://arxiv.org/abs/2607.28700. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_28700.Scheme

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Privacy-Preserving Homomorphic Vector Metrics on BGN (`arXiv:2607.28700`, Section 3.1)

This module formalizes the privacy-preserving multivariate vector analytics algorithms built on
BGN's single-multiplication target-group plane in Section 3.1 (Snippet 2, `main.tex:321-366`),
the Encrypted × Plain linear collapse discussed in Section 4.1 (`main.tex:493`), and the
fixed-point decimal precision scaling bound governing the target-group discrete-logarithm search
space (`main.tex:260, 433-437`).

## Main definitions

* `BGNKey.encDotProduct`: encrypted × encrypted homomorphic dot product in `𝔾_T`
  (Snippet 2, `main.tex:335, 359`).
* `BGNKey.encSqEuclideanDistNeg` and `BGNKey.encSqEuclideanDist`: encrypted × encrypted
  homomorphic squared Euclidean distance via Layer-1 linear subtraction followed by single-depth
  squaring and target-group aggregation (Snippet 2, `main.tex:346-350, 360`).
* `BGNKey.encPlainDotProduct`: encrypted × plain homomorphic dot product remaining strictly in
  Layer 1 (`𝔾₁`, zero pairings, `main.tex:493`).
* `cosineSimilarity`: real cosine similarity on `EuclideanSpace ℝ (Fin d)`.

## Main results

* `BGNKey.decryptT_encDotProduct_int`, `BGNKey.decryptT_encDotProduct_nat`: exact decryption of
  arbitrary-dimensional encrypted dot products in `[0, q₂)`.
* `BGNKey.decryptT_encSqEuclideanDistNeg`, `BGNKey.decryptT_encSqEuclideanDist`: exact decryption
  of arbitrary-dimensional encrypted squared Euclidean distances in `[0, q₂)`.
* `cosineSimilarity_eq_sum_of_norm_eq_one`, `sq_dist_euclideanSpace`: exact bridges to
  `EuclideanSpace ℝ (Fin d)` cosine similarity and squared Euclidean distance.
* `quantized_dot_product_scale`, `quantized_dot_product_bound`: exact `10^(2δ)` scaling and DLP
  search-space growth bound for `δ`-digit fixed-point quantization (`main.tex:260, 435`).
* `snippet2_dot_product`, `snippet2_sq_euclidean_distance`, `snippet2_concrete_947`: exact
  verification of Snippet 2 (`[5, 2, 8]` and `[1, 1, 2]`, yielding `23` and `53`), including an
  unconditional concrete ground witness over `E(𝔽_947)`.
-/

public section

namespace Papers.arxiv_2607_28700

namespace BGNKey

variable {p : ℕ} [Fact p.Prime] (key : BGNKey p)

/-! ### Encrypted × Encrypted Homomorphic Dot Product (Section 3.1, `main.tex:329-338, 359`) -/

/-- Encrypted × encrypted homomorphic dot product of two `d`-dimensional encrypted vectors in
`𝔾_T = μ_n(𝔽_{p²})` (`main.tex:335, 359`). -/
noncomputable def encDotProduct {d : ℕ} (c₁ c₂ : Fin d → key.TorsionG1) : key.TargetGroup :=
  ∏ k : Fin d, key.pairing (c₁ k) (c₂ k)

/-- Exact target-group ciphertext structure of `encDotProduct`. -/
theorem encDotProduct_encrypt₁ {d : ℕ} (u v r s : Fin d → ℤ) :
    key.encDotProduct (fun k ↦ key.encrypt₁Torsion (u k) (r k))
        (fun k ↦ key.encrypt₁Torsion (v k) (s k)) =
      key.encryptT (∑ k : Fin d, u k * v k)
        (∑ k : Fin d,
          (u k * s k + r k * v k + ((key.q₂ * key.r₀ : ℕ) : ℤ) * (r k * s k))) := by
  unfold encDotProduct
  simp_rw [key.pairing_encrypt₁]
  exact key.encryptT_prod Finset.univ _ _

/-- Exact decryption of an arbitrary-dimensional encrypted × encrypted integer dot product
whenever `0 ≤ ∑ u_k v_k < q₂` (`main.tex:338, 359`). -/
theorem decryptT_encDotProduct_int {d : ℕ} (u v r s : Fin d → ℤ)
    (hnonneg : 0 ≤ ∑ k : Fin d, u k * v k)
    (hlt : ∑ k : Fin d, u k * v k < (key.q₂ : ℤ)) :
    key.decryptT
        (key.encDotProduct (fun k ↦ key.encrypt₁Torsion (u k) (r k))
          (fun k ↦ key.encrypt₁Torsion (v k) (s k))) =
      some (∑ k : Fin d, u k * v k).toNat := by
  rw [key.encDotProduct_encrypt₁]
  have hcast : ((∑ k : Fin d, u k * v k).toNat : ℤ) = ∑ k : Fin d, u k * v k :=
    Int.toNat_of_nonneg hnonneg
  have hlt_nat : (∑ k : Fin d, u k * v k).toNat < key.q₂ := by omega
  rw [← hcast]
  exact key.decryptT_encryptT hlt_nat _

/-- Exact decryption of an arbitrary-dimensional encrypted × encrypted natural-number dot product
whenever `∑ u_k v_k < q₂`. -/
theorem decryptT_encDotProduct_nat {d : ℕ} (u v : Fin d → ℕ) (r s : Fin d → ℤ)
    (hlt : ∑ k : Fin d, u k * v k < key.q₂) :
    key.decryptT
        (key.encDotProduct (fun k ↦ key.encrypt₁Torsion (u k : ℤ) (r k))
          (fun k ↦ key.encrypt₁Torsion (v k : ℤ) (s k))) =
      some (∑ k : Fin d, u k * v k) := by
  have hsum : (∑ k : Fin d, (u k : ℤ) * (v k : ℤ)) = ((∑ k : Fin d, u k * v k : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [key.encDotProduct_encrypt₁, hsum]
  exact key.decryptT_encryptT hlt _

/-! ### Encrypted × Encrypted Squared Euclidean Distance (Section 3.1, `main.tex:340-361`) -/

/-- Homomorphic squared Euclidean distance following Snippet 2 (`main.tex:343-350`), where the
second vector is encrypted negated (`Enc₁(-v_k, s_k)`), added linearly in `𝔾₁`, paired to square
each coordinate difference, and aggregated in `𝔾_T`. -/
noncomputable def encSqEuclideanDistNeg {d : ℕ}
    (c₁ c₂neg : Fin d → key.TorsionG1) : key.TargetGroup :=
  ∏ k : Fin d, key.pairing (c₁ k + c₂neg k) (c₁ k + c₂neg k)

/-- Homomorphic squared Euclidean distance using Layer-1 subtraction directly
(`(c₁ k - c₂ k)` squared via pairing and summed in `𝔾_T`, `main.tex:360`). -/
noncomputable def encSqEuclideanDist {d : ℕ}
    (c₁ c₂ : Fin d → key.TorsionG1) : key.TargetGroup :=
  ∏ k : Fin d, key.pairing (c₁ k - c₂ k) (c₁ k - c₂ k)

/-- Exact target-group ciphertext structure of `encSqEuclideanDistNeg`. -/
theorem encSqEuclideanDistNeg_encrypt₁ {d : ℕ} (u v r s : Fin d → ℤ) :
    key.encSqEuclideanDistNeg (fun k ↦ key.encrypt₁Torsion (u k) (r k))
        (fun k ↦ key.encrypt₁Torsion (-v k) (s k)) =
      key.encryptT (∑ k : Fin d, (u k - v k) ^ 2)
        (∑ k : Fin d,
          ((u k - v k) * (r k + s k) + (r k + s k) * (u k - v k) +
            ((key.q₂ * key.r₀ : ℕ) : ℤ) * ((r k + s k) * (r k + s k)))) := by
  unfold encSqEuclideanDistNeg
  have hterm : ∀ k : Fin d,
      key.pairing (key.encrypt₁Torsion (u k) (r k) + key.encrypt₁Torsion (-v k) (s k))
          (key.encrypt₁Torsion (u k) (r k) + key.encrypt₁Torsion (-v k) (s k)) =
        key.encryptT ((u k - v k) ^ 2)
          ((u k - v k) * (r k + s k) + (r k + s k) * (u k - v k) +
            ((key.q₂ * key.r₀ : ℕ) : ℤ) * ((r k + s k) * (r k + s k))) := by
    intro k
    rw [key.encrypt₁Torsion_add, ← sub_eq_add_neg, key.pairing_encrypt₁, sq]
  simp_rw [hterm]
  exact key.encryptT_prod Finset.univ _ _

/-- Exact decryption of `encSqEuclideanDistNeg` for arbitrary integer vectors `u, v : Fin d → ℤ`
whenever `∑ (u_k - v_k)² < q₂` (Snippet 2, `main.tex:340-354, 360`). -/
theorem decryptT_encSqEuclideanDistNeg {d : ℕ} (u v r s : Fin d → ℤ)
    (hlt : ∑ k : Fin d, (u k - v k) ^ 2 < (key.q₂ : ℤ)) :
    key.decryptT
        (key.encSqEuclideanDistNeg (fun k ↦ key.encrypt₁Torsion (u k) (r k))
          (fun k ↦ key.encrypt₁Torsion (-v k) (s k))) =
      some (∑ k : Fin d, (u k - v k) ^ 2).toNat := by
  rw [key.encSqEuclideanDistNeg_encrypt₁]
  have hnonneg : 0 ≤ ∑ k : Fin d, (u k - v k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg (u k - v k)
  have hcast : ((∑ k : Fin d, (u k - v k) ^ 2).toNat : ℤ) = ∑ k : Fin d, (u k - v k) ^ 2 :=
    Int.toNat_of_nonneg hnonneg
  have hlt_nat : (∑ k : Fin d, (u k - v k) ^ 2).toNat < key.q₂ := by omega
  rw [← hcast]
  exact key.decryptT_encryptT hlt_nat _

/-- Exact decryption of `encSqEuclideanDist` (using direct Layer-1 subtraction `c₁ - c₂`) whenever
`∑ (u_k - v_k)² < q₂`. -/
theorem decryptT_encSqEuclideanDist {d : ℕ} (u v r s : Fin d → ℤ)
    (hlt : ∑ k : Fin d, (u k - v k) ^ 2 < (key.q₂ : ℤ)) :
    key.decryptT
        (key.encSqEuclideanDist (fun k ↦ key.encrypt₁Torsion (u k) (r k))
          (fun k ↦ key.encrypt₁Torsion (v k) (s k))) =
      some (∑ k : Fin d, (u k - v k) ^ 2).toNat := by
  have heq :
      key.encSqEuclideanDist (fun k ↦ key.encrypt₁Torsion (u k) (r k))
          (fun k ↦ key.encrypt₁Torsion (v k) (s k)) =
        key.encSqEuclideanDistNeg (fun k ↦ key.encrypt₁Torsion (u k) (r k))
          (fun k ↦ key.encrypt₁Torsion (-v k) (-s k)) := by
    unfold encSqEuclideanDist encSqEuclideanDistNeg
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hsub :
        key.encrypt₁Torsion (u k) (r k) - key.encrypt₁Torsion (v k) (s k) =
          key.encrypt₁Torsion (u k) (r k) + key.encrypt₁Torsion (-v k) (-s k) := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, BGNKey.coe_encrypt₁Torsion]
      rw [key.encrypt₁_sub, key.encrypt₁_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hsub]
  rw [heq]
  exact key.decryptT_encSqEuclideanDistNeg u v r (fun k ↦ -s k) hlt

/-! ### Encrypted × Plain Linear Dot Product (Section 4.1, `main.tex:493`) -/

/-- Encrypted × plain dot product computed purely in Layer 1 (`𝔾₁`) via homomorphic scalar
multiplications and additions, requiring zero bilinear pairings (`main.tex:493`). -/
def encPlainDotProduct {d : ℕ}
    (c : Fin d → (bgnCurve (ZMod p)).toAffine.Point) (w : Fin d → ℤ) :
    (bgnCurve (ZMod p)).toAffine.Point :=
  ∑ k : Fin d, w k • c k

/-- Exact Layer-1 decryption of an encrypted × plain dot product when `0 ≤ ∑ w_k u_k < q₂`
(`main.tex:493`). -/
theorem decrypt₁_encPlainDotProduct {d : ℕ} (u w r : Fin d → ℤ)
    (hnonneg : 0 ≤ ∑ k : Fin d, w k * u k)
    (hlt : ∑ k : Fin d, w k * u k < (key.q₂ : ℤ)) :
    key.decrypt₁ (encPlainDotProduct (fun k ↦ key.encrypt₁ (u k) (r k)) w) =
      some (∑ k : Fin d, w k * u k).toNat := by
  unfold encPlainDotProduct
  rw [key.encrypt₁_linear_comb]
  have hcast : ((∑ k : Fin d, w k * u k).toNat : ℤ) = ∑ k : Fin d, w k * u k :=
    Int.toNat_of_nonneg hnonneg
  have hlt_nat : (∑ k : Fin d, w k * u k).toNat < key.q₂ := by omega
  rw [← hcast]
  exact key.decrypt₁_encrypt₁ hlt_nat _

end BGNKey

/-! ### Real Euclidean Geometry Bridges and Quantization Scaling Bounds -/

/-- Cosine similarity between two vectors in `EuclideanSpace ℝ (Fin d)` (`main.tex:325, 359`). -/
noncomputable def cosineSimilarity {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @inner ℝ _ _ x y / (‖x‖ * ‖y‖)

/-- Section 3.1 (`main.tex:325, 359`): for `L₂`-normalized vectors (`‖x‖ = ‖y‖ = 1`), cosine
similarity equals the Euclidean dot product `∑ k, x_k * y_k`. -/
theorem cosineSimilarity_eq_sum_of_norm_eq_one {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    cosineSimilarity x y = ∑ k : Fin d, x k * y k := by
  rw [cosineSimilarity, hx, hy, mul_one, div_one, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm (y k) (x k)

/-- Section 3.1 (`main.tex:340-360`): squared Euclidean distance in `EuclideanSpace ℝ (Fin d)`
equals the coordinate sum of squared differences `∑ k, (x_k - y_k)²`. -/
theorem sq_dist_euclideanSpace {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ^ 2 = ∑ k : Fin d, (x k - y k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.dist_eq, sq_abs]

/-- Fixed-point decimal scaling identity (`main.tex:260, 433-437`): encoding vectors at `δ` decimal
places (`x_k = u_k / 10^δ`, `y_k = v_k / 10^δ`) scales the integer dot product by `10^(2δ)`. -/
theorem quantized_dot_product_scale {d : ℕ} (δ : ℕ) (u v : Fin d → ℤ) :
    ∑ k : Fin d, ((u k : ℝ) / (10 : ℝ) ^ δ) * ((v k : ℝ) / (10 : ℝ) ^ δ) =
      ((∑ k : Fin d, u k * v k : ℤ) : ℝ) / (10 : ℝ) ^ (2 * δ) := by
  have h10 : ((10 : ℝ) ^ δ) * ((10 : ℝ) ^ δ) = (10 : ℝ) ^ (2 * δ) := by
    rw [← pow_add, two_mul]
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_mul_div_comm, h10, Int.cast_mul]

/-- Discrete-logarithm search-space growth bound (`main.tex:260, 435`): if `δ`-digit quantized
coordinates satisfy `|u_k| ≤ B * 10^δ` and `|v_k| ≤ B * 10^δ`, then the integer target-group
dot product is bounded by `d * B² * 10^(2δ)`, growing exponentially in `δ`. -/
theorem quantized_dot_product_bound {d δ B : ℕ} (u v : Fin d → ℤ)
    (hu : ∀ k : Fin d, |u k| ≤ (B : ℤ) * (10 : ℤ) ^ δ)
    (hv : ∀ k : Fin d, |v k| ≤ (B : ℤ) * (10 : ℤ) ^ δ) :
    |∑ k : Fin d, u k * v k| ≤ (d : ℤ) * (B : ℤ) ^ 2 * (10 : ℤ) ^ (2 * δ) := by
  calc |∑ k : Fin d, u k * v k|
      ≤ ∑ k : Fin d, |u k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, ((B : ℤ) ^ 2 * (10 : ℤ) ^ (2 * δ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        have hmul : |u k| * |v k| ≤ ((B : ℤ) * (10 : ℤ) ^ δ) * ((B : ℤ) * (10 : ℤ) ^ δ) :=
          mul_le_mul (hu k) (hv k) (abs_nonneg _) (by positivity)
        have hpow : ((B : ℤ) * (10 : ℤ) ^ δ) * ((B : ℤ) * (10 : ℤ) ^ δ) =
            (B : ℤ) ^ 2 * (10 : ℤ) ^ (2 * δ) := by
          rw [two_mul, pow_add]
          ring
        linarith
    _ = (d : ℤ) * (B : ℤ) ^ 2 * (10 : ℤ) ^ (2 * δ) := by
        simp [mul_assoc]

/-! ### Snippet 2 Exact Verifications (`main.tex:329-354`) -/

/-- Snippet 2 `test_dot_product` (`main.tex:329-338`): encrypted dot product of `[5, 2, 8]` and
`[1, 1, 2]` decrypts to `5*1 + 2*1 + 8*2 = 23` for any `BGNKey` with `23 < q₂`. -/
theorem snippet2_dot_product {p : ℕ} [Fact p.Prime] (key : BGNKey p)
    (hq₂ : 23 < key.q₂) (r s : Fin 3 → ℤ) :
    let u : Fin 3 → ℕ := ![5, 2, 8]
    let v : Fin 3 → ℕ := ![1, 1, 2]
    key.decryptT
      (key.encDotProduct (fun k ↦ key.encrypt₁Torsion (u k : ℤ) (r k))
        (fun k ↦ key.encrypt₁Torsion (v k : ℤ) (s k))) = some 23 := by
  have hsum : ∑ k : Fin 3, (![5, 2, 8] : Fin 3 → ℕ) k * (![1, 1, 2] : Fin 3 → ℕ) k = 23 := by
    decide
  simpa [hsum] using key.decryptT_encDotProduct_nat ![5, 2, 8] ![1, 1, 2] r s (hsum ▸ hq₂)

/-- Snippet 2 `test_squared_euclidean_distance` (`main.tex:340-354`): encrypted squared Euclidean
distance of `[5, 2, 8]` and `[1, 1, 2]` (encrypted negated as `[-1, -1, -2]`) decrypts to
`(5-1)² + (2-1)² + (8-2)² = 53` for any `BGNKey` with `53 < q₂`. -/
theorem snippet2_sq_euclidean_distance {p : ℕ} [Fact p.Prime] (key : BGNKey p)
    (hq₂ : 53 < key.q₂) (r s : Fin 3 → ℤ) :
    let u : Fin 3 → ℤ := ![5, 2, 8]
    let v : Fin 3 → ℤ := ![1, 1, 2]
    key.decryptT
      (key.encSqEuclideanDistNeg (fun k ↦ key.encrypt₁Torsion (u k) (r k))
        (fun k ↦ key.encrypt₁Torsion (-v k) (s k))) = some 53 := by
  have hsum : ∑ k : Fin 3, ((![5, 2, 8] : Fin 3 → ℤ) k - (![1, 1, 2] : Fin 3 → ℤ) k) ^ 2 = 53 := by
    decide
  have hlt : ∑ k : Fin 3, ((![5, 2, 8] : Fin 3 → ℤ) k - (![1, 1, 2] : Fin 3 → ℤ) k) ^ 2 <
      (key.q₂ : ℤ) := by
    rw [hsum]
    exact_mod_cast hq₂
  simpa [hsum] using key.decryptT_encSqEuclideanDistNeg ![5, 2, 8] ![1, 1, 2] r s hlt

/-- Unconditional concrete ground witness for Snippet 2 (`main.tex:329-354`) over `E(𝔽_947)`
(`q₁ = 3, q₂ = 79, l = 4, n = 237`): both the encrypted dot product (`23`) and encrypted squared
Euclidean distance (`53`) evaluate and decrypt exactly with arbitrary blinding scalars. -/
theorem snippet2_concrete_947 (r s : Fin 3 → ℤ) :
    ∃ (hp : Fact (Nat.Prime 947)) (key : @BGNKey 947 hp),
      key.decryptT
        (key.encDotProduct (fun k ↦ key.encrypt₁Torsion ((![5, 2, 8] : Fin 3 → ℕ) k : ℤ) (r k))
          (fun k ↦ key.encrypt₁Torsion ((![1, 1, 2] : Fin 3 → ℕ) k : ℤ) (s k))) = some 23 ∧
      key.decryptT
        (key.encSqEuclideanDistNeg (fun k ↦ key.encrypt₁Torsion ((![5, 2, 8] : Fin 3 → ℤ) k) (r k))
          (fun k ↦ key.encrypt₁Torsion (-((![1, 1, 2] : Fin 3 → ℤ) k)) (s k))) = some 53 := by
  obtain ⟨hp, key, _, hq₂, _⟩ := nonempty_bgnKey_947
  exact ⟨hp, key, snippet2_dot_product key (by omega) r s,
    snippet2_sq_euclidean_distance key (by omega) r s⟩

end Papers.arxiv_2607_28700
