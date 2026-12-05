module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Lingen Ding, "A common
   interleaver for two antichain polynomials on $[k]$$\times$ $P_{n,s}$", arXiv:2609.25717,
   https://arxiv.org/abs/2609.25717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25717.Defs
public import Papers.arxiv_2609_25717.Enumeration
public import Papers.arxiv_2609_25717.Bivariate
public import Papers.arxiv_2609_25717.StablePencil
public import PaperLib.Analysis.Interlacing.ChudnovskySeymour

/-!
# Real Stability of Bivariate Pencils and Common Interleavers on `[k] × P_{n,s}`

Completes Section 3 of Jian Ding and Lingen Ding, *"A common interleaver for two antichain
polynomials on `[k] × P_{n,s}`"* (`arXiv:2609.25717`): factors the bivariate boundary pencil
`\Phi_\lambda(u, v) = \mathcal{F}^k_{n,s}(u, v) + \lambda(\mathcal{F}^k_{n,s+1}(u, v) -
\mathcal{F}^k_{n,s}(u, v))` into rank-one form, establishes real stability of `\Phi_\lambda`,
states the Chudnovsky–Seymour compatibility criterion and bounded-degree coefficient-limit
real-rootedness lemma, proves Theorem `thm:main` (existence of a common interleaver for
`\mathcal{L}^k_{n,s}` and `\mathcal{R}^k_{n,s}`), deduces real-rootedness of the antichain
generating polynomial of `[k] × [2] × [n]` at `s = n - 1` (Ding–Dong Conjecture 4.3), and
verifies a concrete common interleaver witness at `(k, n, s) = (1, 2, 0)`.

## Main declarations

- `bivarF_pencil_eq_rankOne`: rank-one factorization `\eqref{eq:Phi-factor}` of `\Phi_\lambda`.
- `isRealStableBivariate_bivarF_pencil`: Theorem `thm:stable-pencil` (`\eqref{eq:Phi}`), real
  stability of `\Phi_\lambda(u, v)` for `n, k ≥ 1`, `0 ≤ s ≤ n - 1`, and `\lambda ≥ 0`.
- `chudnovskySeymour_family_iff`, `chudnovskySeymour_pair`: Theorem `thm:CS` (Chudnovsky–Seymour
  compatibility criterion for finite families and pairs).
- `splits_of_tendsto_coeff`: Lemma `lem:RT` (preservation of real-rootedness under bounded-degree
  coefficientwise limits).
- `isCompatiblePair_LPoly_RPoly`: compatibility of `\mathcal{L}^k_{n,s}` and
  `\mathcal{R}^k_{n,s}`.
- `exists_commonInterleaver_LPoly_RPoly`: Theorem `thm:main` (`\eqref{eq:L-R}`), existence of a
  common interleaver for `\mathcal{L}^k_{n,s}` and `\mathcal{R}^k_{n,s}`.
- `antichainPoly_prod_two_chain_splits`: real-rootedness of `\mathcal{N}_{[k]\times[2]\times[n]}`
  obtained at `s = n - 1` (Ding–Dong Conjecture 4.3).
- `exists_commonInterleaver_witness_1_2_0`: concrete non-vacuity witness at `(k, n, s) = (1, 2, 0)`.

## Source correspondence

- In `arXiv:2609.25717`
  (`A-common-interleaver-for-two-antichain-polynomials-on-__k_____P__n,s_.tex`):
  - Section 3 (`\eqref{eq:Phi-factor}`): `bivarF_pencil_eq_rankOne`.
  - Section 3 (`\label{thm:stable-pencil}`, `\eqref{eq:Phi}`):
    `isRealStableBivariate_bivarF_pencil`.
  - Section 3 (`\label{thm:CS}`): `chudnovskySeymour_family_iff`, `chudnovskySeymour_pair`.
  - Section 3 (`\label{lem:RT}`): `splits_of_tendsto_coeff`.
  - Section 1 & Section 3 (`\label{thm:main}`, `\eqref{eq:L-R}`, `\eqref{eq:p-lambda}`):
    `isCompatiblePair_LPoly_RPoly`, `exists_commonInterleaver_LPoly_RPoly`.
  - Abstract & Section 1 (`s = n - 1` implication to Conjecture 4.3):
    `antichainPoly_prod_two_chain_splits`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25717

open Filter Polynomial Topology

/-! ### Rank-One Factorization and Real Stability of `\Phi_\lambda` -/

/-- Rank-one factorization of the bivariate boundary pencil
`\Phi_\lambda(u, v) = \mathcal{F}^k_{n,s}(u, v) + \lambda(\mathcal{F}^k_{n,s+1}(u, v) -
\mathcal{F}^k_{n,s}(u, v))` when `1 ≤ n`, `1 ≤ k`, and `s ≤ n - 1`. -/
theorem bivarF_pencil_eq_rankOne {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : s ≤ n - 1)
    (lam : ℝ) :
    let A := HPoly n k
    let B := HPoly s k
    let Delta := HPoly (s + 1) k - HPoly s k
    let C_lam := B + C lam * Delta
    let N_lam := TOp B + C lam * Delta
    let eta : ℝ := ((k : ℝ) + 1) * ((s : ℝ) + 1) / ((n : ℝ) * k)
    bivarF k n s + MvPolynomial.C lam * (bivarF k n (s + 1) - bivarF k n s) =
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) A *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) C_lam -
        MvPolynomial.C eta *
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (TOp A) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) N_lam) := by
  intro A B Delta C_lam N_lam eta
  have hsn : s ≤ n := by omega
  have hs1n : s + 1 ≤ n := by omega
  rw [bivarF_eq_rankOne hn hk hsn, bivarF_eq_rankOne hn hk hs1n]
  have hadj := congrArg (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))
    (TOp_HPoly_adj_eq s hk)
  have hC_alg : ∀ x : ℝ,
      (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) (C x) = MvPolynomial.C x :=
    fun x ↦ Polynomial.aeval_C _ x
  simp only [map_sub, map_mul, hC_alg] at hadj
  have hlam_alg :
      (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)) (C lam) = MvPolynomial.C lam :=
    Polynomial.aeval_C _ lam
  dsimp only [A, B, Delta, C_lam, N_lam, eta]
  simp only [map_add, map_sub, map_mul, hlam_alg]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff1 :
      (MvPolynomial.C (((k : ℝ) + 1) * ((s : ℝ) + 1) / ((n : ℝ) * k)) : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.C (((k : ℝ) + 1) / (n : ℝ)) * MvPolynomial.C (((s : ℝ) + 1) / k) := by
    rw [← map_mul]
    congr 1
    field_simp [hn_ne, hk_ne]
  have hcoeff2 :
      (MvPolynomial.C (((k : ℝ) + 1) * (((s + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) * k)) :
          MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.C (((k : ℝ) + 1) / (n : ℝ)) * MvPolynomial.C (((s : ℝ) + 2) / k) := by
    rw [← map_mul]
    congr 1
    push_cast
    field_simp [hn_ne, hk_ne]
    ring
  rw [hcoeff1, hcoeff2]
  calc
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (HPoly n k) *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly s k) -
        MvPolynomial.C (((k : ℝ) + 1) / (n : ℝ)) * MvPolynomial.C (((s : ℝ) + 1) / k) *
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly n k)) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly s k)))) +
      MvPolynomial.C lam *
        ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (HPoly n k) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly (s + 1) k) -
          MvPolynomial.C (((k : ℝ) + 1) / (n : ℝ)) * MvPolynomial.C (((s : ℝ) + 2) / k) *
            (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly n k)) *
              Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
                (TOp (HPoly (s + 1) k)))) -
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (HPoly n k) *
            Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly s k) -
          MvPolynomial.C (((k : ℝ) + 1) / (n : ℝ)) * MvPolynomial.C (((s : ℝ) + 1) / k) *
            (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly n k)) *
              Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
                (TOp (HPoly s k)))))
    _ = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (HPoly n k) *
          (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly s k) +
            MvPolynomial.C lam *
              (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly (s + 1) k) -
                Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly s k))) -
        MvPolynomial.C (((k : ℝ) + 1) / (n : ℝ)) *
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly n k)) *
          (MvPolynomial.C (((s : ℝ) + 1) / k) *
              Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly s k)) +
            MvPolynomial.C lam *
              (MvPolynomial.C (((s : ℝ) + 2) / k) *
                  Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
                    (TOp (HPoly (s + 1) k)) -
                MvPolynomial.C (((s : ℝ) + 1) / k) *
                  Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)
                    (TOp (HPoly s k)))) := by ring
    _ = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (HPoly n k) *
          (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly s k) +
            MvPolynomial.C lam *
              (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly (s + 1) k) -
                Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly s k))) -
        MvPolynomial.C (((k : ℝ) + 1) / (n : ℝ)) * MvPolynomial.C (((s : ℝ) + 1) / k) *
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly n k)) *
            (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (TOp (HPoly s k)) +
               MvPolynomial.C lam *
                (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly (s + 1) k) -
                  Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) (HPoly s k)))) := by
          rw [hadj]
          ring

/-- For `n, k ≥ 1`, `0 ≤ s ≤ n - 1`, and `\lambda ≥ 0`, the bivariate boundary pencil
`\Phi_\lambda(u, v) = \mathcal{F}^k_{n,s}(u, v) + \lambda(\mathcal{F}^k_{n,s+1}(u, v) -
\mathcal{F}^k_{n,s}(u, v))` is real stable. -/
theorem isRealStableBivariate_bivarF_pencil {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hs : s ≤ n - 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsRealStableBivariate
      (bivarF k n s + MvPolynomial.C lam * (bivarF k n (s + 1) - bivarF k n s)) := by
  rw [bivarF_pencil_eq_rankOne hn hk hs lam]
  exact isRealStableBivariate_rankOnePencil hn hk hs hlam

/-! ### Chudnovsky–Seymour Criterion and Bounded-Degree Coefficient Limits -/

/-- Chudnovsky–Seymour compatibility criterion: a finite family of positive-leading real-rooted
polynomials is compatible if and only if it admits a positive-leading real-rooted common
interleaver. -/
theorem chudnovskySeymour_family_iff {ι : Type*} (s : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i ∈ s, (p i).IsPosLeadRealRooted) :
    Polynomial.IsCompatibleFamily s p ↔
      ∃ h : ℝ[X], h.IsPosLeadRealRooted ∧ ∀ i ∈ s, Interlaces (p i) h := by
  rw [chudnovskySeymour_iff s p hp]
  refine ⟨fun ⟨h, hh, hint⟩ ↦ ⟨h, hh, fun i hi ↦
      ⟨(hp i hi).ne_zero, hh.ne_zero, (hp i hi).splits, hh.splits, hint i hi⟩⟩,
    fun ⟨h, hh, hint⟩ ↦ ⟨h, hh, fun i hi ↦ (hint i hi).2.2.2.2⟩⟩

/-- Pair specialization of the Chudnovsky–Seymour compatibility criterion: any compatible pair of
positive-leading real-rooted polynomials admits a common interleaver. -/
theorem chudnovskySeymour_pair {p q : ℝ[X]}
    (hp : p.IsPosLeadRealRooted) (hq : q.IsPosLeadRealRooted)
    (hcomp : Polynomial.IsCompatiblePair p q) :
    ∃ h : ℝ[X], IsCommonInterleaver h p q := by
  obtain ⟨h, hh, hph, hqh⟩ := (isCompatiblePair_iff_exists_commonInterleaver hp hq).mp hcomp
  exact ⟨h, ⟨hp.ne_zero, hh.ne_zero, hp.splits, hh.splits, hph⟩,
    ⟨hq.ne_zero, hh.ne_zero, hq.splits, hh.splits, hqh⟩⟩

/-- Real-rootedness is preserved under coefficientwise limits of polynomials of degree at most
`d`. -/
theorem splits_of_tendsto_coeff {d : ℕ} {P : ℕ → ℝ[X]} {p : ℝ[X]}
    (hP : ∀ m, (P m).Splits) (hdegP : ∀ m, (P m).natDegree ≤ d)
    (hdegp : p.natDegree ≤ d)
    (hlim : ∀ j ∈ Finset.range (d + 1),
      Filter.Tendsto (fun m ↦ (P m).coeff j) Filter.atTop (nhds (p.coeff j))) :
    p.Splits := by
  refine isRealHyperbolic_iff_splits.mp
    (isRealHyperbolic_of_tendsto_coeff
      (fun m ↦ isRealHyperbolic_iff_splits.mpr (hP m)) hdegP hdegp fun j ↦ ?_)
  by_cases hj : j ∈ Finset.range (d + 1)
  · exact hlim j hj
  · have hgt : d < j := by
      rw [Finset.mem_range] at hj
      omega
    have hPm0 : ∀ m, (P m).coeff j = 0 := fun m ↦
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegP m) hgt)
    have hp0 : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegp hgt)
    simp only [hPm0, hp0]
    exact tendsto_const_nhds

/-! ### Proof of Theorem `thm:main` and Application at `s = n - 1` -/

private lemma aeval_diag_mvPolynomial (q : MvPolynomial (Fin 2) ℝ) (z : ℂ) :
    aeval z (MvPolynomial.eval₂ C (fun _ : Fin 2 ↦ (X : ℝ[X])) q) =
      MvPolynomial.aeval ![z, z] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.aeval_C, aeval_C]
  | add p q hp hq => simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X,
      aeval_X, hp]
    fin_cases i <;> rfl

private lemma diagF_pencil_eq_eval₂_bivarF_pencil (k n s : ℕ) (lam : ℝ) :
    diagF k n s + C lam * (diagF k n (s + 1) - diagF k n s) =
      MvPolynomial.eval₂ C (fun _ : Fin 2 ↦ (X : ℝ[X]))
        (bivarF k n s + MvPolynomial.C lam * (bivarF k n (s + 1) - bivarF k n s)) := by
  let φ : MvPolynomial (Fin 2) ℝ →+* ℝ[X] :=
    MvPolynomial.eval₂Hom C (fun _ : Fin 2 ↦ (X : ℝ[X]))
  change φ (bivarF k n s) + C lam * (φ (bivarF k n (s + 1)) - φ (bivarF k n s)) =
    φ (bivarF k n s + MvPolynomial.C lam * (bivarF k n (s + 1) - bivarF k n s))
  simp only [map_add, map_sub, map_mul, φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]

private lemma diagF_pencil_splits {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : s ≤ n - 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (diagF k n s + C lam * (diagF k n (s + 1) - diagF k n s)).Splits := by
  rw [diagF_pencil_eq_eval₂_bivarF_pencil]
  refine isRealHyperbolic_iff_splits.mp (isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz ↦ ?_)
  rw [aeval_diag_mvPolynomial]
  exact isRealStableBivariate_bivarF_pencil hn hk hs hlam z z hz hz

private lemma diagF_sub_splits {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : s ≤ n - 1) :
    (diagF k n (s + 1) - diagF k n s).Splits := by
  let f := diagF k n s
  let g := diagF k n (s + 1) - diagF k n s
  let d := max f.natDegree g.natDegree
  let P : ℕ → ℝ[X] := fun m ↦ C (((m : ℝ) + 1)⁻¹) * (f + C ((m : ℝ) + 1) * g)
  refine splits_of_tendsto_coeff (d := d) (P := P) ?_ ?_ (le_max_right _ _) fun j _ ↦ ?_
  · intro m
    exact (diagF_pencil_splits hn hk hs (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).C_mul _
  · intro m
    have h1 : (P m).natDegree ≤ (f + C ((m : ℝ) + 1) * g).natDegree :=
      natDegree_C_mul_le _ _
    have h2 : (f + C ((m : ℝ) + 1) * g).natDegree ≤ d :=
      (natDegree_add_le _ _).trans (max_le (le_max_left _ _)
        ((natDegree_C_mul_le _ _).trans (le_max_right _ _)))
    exact h1.trans h2
  · have hcoeff : ∀ m : ℕ, (P m).coeff j = ((m : ℝ) + 1)⁻¹ * f.coeff j + g.coeff j := fun m ↦ by
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [P, coeff_C_mul, coeff_add]
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    simp_rw [hcoeff]
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [g] using (hinv.mul_const (f.coeff j)).add_const (g.coeff j)

/-- Compatibility of the two boundary sums `\mathcal{L}^k_{n,s}` and `\mathcal{R}^k_{n,s}`
when `n, k ≥ 1` and `0 ≤ s ≤ n - 1`. -/
theorem isCompatiblePair_LPoly_RPoly {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : s ≤ n - 1) :
    Polynomial.IsCompatiblePair (LPoly k n s) (RPoly k n s) := by
  obtain ⟨hL_eq, hR_eq⟩ := endpoint_identities hn hk hs
  have hL_ne : LPoly k n s ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    rw [hL_eq, coeff_zero_diagF, coeff_zero] at hc
    norm_num at hc
  have hR_ne : RPoly k n s ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    rw [coeff_one_RPoly hn hk hs, coeff_zero] at hc
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    linarith
  refine ⟨hL_ne, hR_ne, fun α β hα hβ hpos ↦ ?_⟩
  have hcomb_ne : C α * LPoly k n s + C β * RPoly k n s ≠ 0 := by
    intro h0
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
      simp only [C_0, zero_mul, zero_add, coeff_C_mul, coeff_one_RPoly hn hk hs,
        coeff_zero, mul_eq_zero] at hc
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rcases hc with hβ0 | hk0 <;> linarith
    · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
      simp only [coeff_add, coeff_C_mul, hL_eq, coeff_zero_diagF, mul_one, coeff_zero] at hc
      have hR0 : 0 ≤ β * (RPoly k n s).coeff 0 := mul_nonneg hβ (coeff_RPoly_nonneg k n s 0)
      linarith
  refine ⟨hcomb_ne, ?_⟩
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp only [C_0, zero_mul, zero_add, hR_eq]
    exact (diagF_sub_splits hn hk hs).C_mul β
  · have hfac : C α * LPoly k n s + C β * RPoly k n s =
        C α * (diagF k n s + C (β / α) * (diagF k n (s + 1) - diagF k n s)) := by
      rw [hL_eq, hR_eq, mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hα_pos.ne']
    rw [hfac]
    exact (diagF_pencil_splits hn hk hs (div_nonneg hβ hα_pos.le)).C_mul α

/-- For `n, k ≥ 1` and `0 ≤ s ≤ n - 1`, the two boundary sums `\mathcal{L}^k_{n,s}(x)` and
`\mathcal{R}^k_{n,s}(x)` admit a common interleaver. -/
theorem exists_commonInterleaver_LPoly_RPoly {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hs : s ≤ n - 1) :
    ∃ h : ℝ[X], IsCommonInterleaver h (LPoly k n s) (RPoly k n s) := by
  have hcomp := isCompatiblePair_LPoly_RPoly hn hk hs
  obtain ⟨hL_eq, _⟩ := endpoint_identities hn hk hs
  have hL_pos : (LPoly k n s).IsPosLeadRealRooted := by
    refine ⟨?_, leadingCoeff_pos_of_coeff_nonneg hcomp.ne_zero_left (coeff_LPoly_nonneg k n s)⟩
    rw [hL_eq]
    simpa only [C_0, zero_mul, add_zero] using diagF_pencil_splits hn hk hs le_rfl
  have hR_sp : (RPoly k n s).Splits := by
    simpa using (hcomp.2.2 0 1 le_rfl zero_le_one (by norm_num)).2
  have hR_pos : (RPoly k n s).IsPosLeadRealRooted :=
    ⟨hR_sp, leadingCoeff_pos_of_coeff_nonneg hcomp.ne_zero_right (coeff_RPoly_nonneg k n s)⟩
  exact chudnovskySeymour_pair hL_pos hR_pos hcomp

/-! ### Real-Rootedness at `s = n - 1` -/

private def ferrersTopOrderIso (k n : ℕ) :
    FerrersPoset k n n ≃o Chain k × (Chain 2 × Chain n) where
  toFun := Subtype.val
  invFun x :=
    ⟨x, (mem_ferrersIdeal_iff le_rfl x.2).mpr
      (by
        rcases chain_two_cases x.2.1 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2, chain_le x.2.2⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma antichainPoly_congr {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) :
    antichainPoly P = antichainPoly Q := by
  classical
  rw [antichainPoly_def, antichainPoly_def]
  let φ : Order.Antichain P ≃ Order.Antichain Q := Order.Antichain.map e
  refine Finset.sum_bij (fun A _ ↦ φ A) (fun _ _ ↦ mem_antichainFinset _) ?_ ?_ ?_
  · intro A₁ _ A₂ _ h
    exact φ.injective h
  · intro B _
    exact ⟨φ.symm B, mem_antichainFinset _, φ.apply_symm_apply B⟩
  · intro A _
    symm
    congr 1
    change ((Order.Antichain.map e A : Set Q)).ncard = (A : Set P).ncard
    rw [Order.Antichain.coe_map, Set.ncard_image_of_injective _ e.injective]

/-- For all `n, k ≥ 1`, the antichain generating polynomial `\mathcal{N}_{[k]\times[2]\times[n]}(x)`
is positive-leading and splits over `ℝ`. -/
theorem antichainPoly_prod_two_chain_splits {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (antichainPoly (Chain k × (Chain 2 × Chain n))).IsPosLeadRealRooted := by
  have heq : antichainPoly (Chain k × (Chain 2 × Chain n)) =
      LPoly k n (n - 1) + RPoly k n (n - 1) := by
    rw [← antichainPoly_congr (ferrersTopOrderIso k n), ← diagF_eq_antichainPoly]
    obtain ⟨hL, hR⟩ := endpoint_identities hn hk (le_rfl : n - 1 ≤ n - 1)
    rw [hL, hR, Nat.sub_add_cancel hn]
    ring
  rw [heq]
  have hcomp := isCompatiblePair_LPoly_RPoly hn hk (le_rfl : n - 1 ≤ n - 1)
  have hsum : C (1 : ℝ) * LPoly k n (n - 1) + C (1 : ℝ) * RPoly k n (n - 1) =
      LPoly k n (n - 1) + RPoly k n (n - 1) := by
    rw [C_1, one_mul, one_mul]
  have h1 := hcomp.2.2 1 1 zero_le_one zero_le_one (by norm_num)
  rw [hsum] at h1
  exact ⟨h1.2, leadingCoeff_pos_of_coeff_nonneg h1.1
    (coeff_add_nonneg (coeff_LPoly_nonneg k n (n - 1)) (coeff_RPoly_nonneg k n (n - 1)))⟩

/-! ### Concrete Non-Vacuity Witness at `(k, n, s) = (1, 2, 0)` -/

/-- Concrete intended-domain witness at `(k, n, s) = (1, 2, 0)`: `\mathcal{L}^1_{2,0}(x) = 1 + 2x`
and `\mathcal{R}^1_{2,0}(x) = x + x^2` admit the explicit common interleaver `h(x) = x(x + 1)`. -/
theorem exists_commonInterleaver_witness_1_2_0 :
    LPoly 1 2 0 = 1 + C 2 * X ∧
      RPoly 1 2 0 = X + X ^ 2 ∧
      IsCommonInterleaver (X * (X + 1)) (LPoly 1 2 0) (RPoly 1 2 0) := by
  have hz0 : chooseZ 0 0 = 1 := chooseZ_natCast 0 0
  have hz1 : chooseZ 1 0 = 1 := chooseZ_natCast 1 0
  have hz11 : chooseZ 1 1 = 1 := chooseZ_natCast 1 1
  have hL : LPoly 1 2 0 = 1 + C 2 * X := by
    rw [LPoly_eq_diagF (by decide : 1 ≤ 1) (by decide : 0 ≤ 2), diagF_def,
      bivarF_eq_sum_chooseZ (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 0 ≤ 2)]
    simp [Finset.sum_range_succ, chooseZ_of_neg, C_ofNat]
  have hR : RPoly 1 2 0 = X + X ^ 2 := by
    rw [RPoly_eq_diagF_sub (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 0 ≤ 2 - 1),
      diagF_def, diagF_def,
      bivarF_eq_sum_chooseZ (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 1 ≤ 2),
      bivarF_eq_sum_chooseZ (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 0 ≤ 2)]
    have h21 : (2 : MvPolynomial (Fin 2) ℝ) - 1 = 1 := by norm_num
    suffices (1 : ℝ[X]) + X + (2 * X + X * X) - (1 + 2 * X) = X + X ^ 2 by
      simpa [Finset.sum_range_succ, chooseZ_of_neg, hz0, hz1, hz11, h21,
        MvPolynomial.eval₂_natCast] using this
    ring
  refine ⟨hL, hR, ?_⟩
  rw [hL, hR]
  have hh0 : (X * (X + 1) : ℝ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval 1) h0
    simp at hev
  have hL0 : (1 + C 2 * X : ℝ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0
    simp at hev
  have hR0 : (X + X ^ 2 : ℝ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : ℝ[X] ↦ p.eval 1) h0
    simp at hev
  have hL_eq : (1 + C 2 * X : ℝ[X]) = C 2 * (X - C (-(1 / 2 : ℝ))) := by
    rw [map_neg, mul_sub, mul_neg, sub_neg_eq_add, ← C_mul]
    norm_num
    ring
  have hR_eq : (X + X ^ 2 : ℝ[X]) = (X - C 0) * (X - C (-1)) := by
    simp only [C_0, sub_zero, map_neg, C_1]
    ring
  have hh_eq : (X * (X + 1) : ℝ[X]) = (X - C 0) * (X - C (-1)) := by
    simp only [C_0, sub_zero, map_neg, C_1]
    ring
  have hh_sp : (X * (X + 1) : ℝ[X]).Splits := by
    rw [hh_eq]
    exact (Splits.X_sub_C 0).mul (Splits.X_sub_C (-1))
  have hL_sp : (1 + C 2 * X : ℝ[X]).Splits := by
    rw [hL_eq]
    exact (Splits.X_sub_C (-(1 / 2 : ℝ))).C_mul 2
  have hR_sp : (X + X ^ 2 : ℝ[X]).Splits := by
    rw [hR_eq]
    exact (Splits.X_sub_C 0).mul (Splits.X_sub_C (-1))
  have hh_roots : (X * (X + 1) : ℝ[X]).roots = 0 ::ₘ {-1} := by
    rw [hh_eq, roots_mul (mul_ne_zero (X_sub_C_ne_zero 0) (X_sub_C_ne_zero (-1))),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hL_roots : (1 + C 2 * X : ℝ[X]).roots = {-(1 / 2 : ℝ)} := by
    rw [hL_eq, roots_C_mul _ (by norm_num), roots_X_sub_C]
  have hR_roots : (X + X ^ 2 : ℝ[X]).roots = 0 ::ₘ {-1} := by
    rw [hR_eq, roots_mul (mul_ne_zero (X_sub_C_ne_zero 0) (X_sub_C_ne_zero (-1))),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  refine isCommonInterleaver_of_hasInterlacingRoots hh0 hL0 hR0 hh_sp hL_sp hR_sp ?_ ?_
  · rw [hasInterlacingRoots_iff_count_ge (1 + C 2 * X) (X * (X + 1)), hL_roots, hh_roots]
    refine ⟨Or.inr rfl, fun t ↦ ?_⟩
    simp only [Multiset.filter_singleton, Multiset.filter_cons]
    split_ifs <;> simp <;> linarith
  · rw [hasInterlacingRoots_iff_count_ge (X + X ^ 2) (X * (X + 1)), hR_roots, hh_roots]
    refine ⟨Or.inl rfl, fun t ↦ ?_⟩
    simp only [Multiset.filter_cons, Multiset.filter_singleton]
    split_ifs <;> simp

end Papers.arxiv_2609_25717
