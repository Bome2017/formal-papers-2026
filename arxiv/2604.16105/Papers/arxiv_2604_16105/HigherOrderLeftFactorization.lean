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

public import Papers.arxiv_2604_16105.HigherOrderFibreDecoding
public import Papers.arxiv_2604_16105.LeftFactorization

/-!
# Higher-Order Diagonal Sums, Symbolic Composition, and Left Factorisation

This module provides the multivariate symbolic composition and left-factorisation machinery
required by Subsection 6.2 (`\label{subsec:ordermrad}`, lines 1621–1651) and Subsection 6.3
(line 1679) of Eimear Byrne, Alain Couvreur, and Lucien François, *"Decoding Algorithms for
Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Higher-Order Diagonal Shifts and Support Embeddings**:
   - `diagShiftHigher`, `diagSetAddHigher`, `embedNatHigher`, `boxFinset`, and
     `diagSetAddFinHigher`.

2. **Frobenius Powers and Symbolic Left Composition (`frobPowMulti`, `compMulti`)**:
   - Definition and algebraic identities for $V(P(X_1, \dots, X_m))$, support containment
     `supp_compMulti_subset`, `compMulti_apply`, `compMulti_apply_eq_sum`, and evaluation
     compatibility `evalMultilinear_compMulti`.

3. **Higher-Order Left Factorisation (`algHigherLeftFactor`)**:
   - Higher-order recursive inverse-Frobenius coefficient formula
     `coeff_eq_invFrobPow_of_compMulti` generalizing Equation (24).
   - Well-founded left-factorisation algorithm `algHigherLeftFactor` along diagonals and exact
     recovery theorem `algHigherLeftFactor_compMulti`.

## Main declarations

- `Papers.arxiv_2604_16105.diagShiftHigher`, `Papers.arxiv_2604_16105.diagSetAddHigher`,
  `Papers.arxiv_2604_16105.embedNatHigher`, `Papers.arxiv_2604_16105.boxFinset`,
  `Papers.arxiv_2604_16105.diagSetAddFinHigher`
- `Papers.arxiv_2604_16105.frobPowMulti`, `Papers.arxiv_2604_16105.compMulti`,
  `Papers.arxiv_2604_16105.supp_compMulti_subset`,
  `Papers.arxiv_2604_16105.evalMultilinear_compMulti`
- `Papers.arxiv_2604_16105.coeff_eq_invFrobPow_of_compMulti`,
  `Papers.arxiv_2604_16105.algHigherLeftFactor`,
  `Papers.arxiv_2604_16105.algHigherLeftFactor_compMulti`

## Source correspondence

- Subsection 6.2 (`\label{subsec:ordermrad}`, lines 1624–1650): diagonal shifts, symbolic
  composition $V(f(X_1, \dots, X_m))$, and multivariate left factorisation generalizing
  Algorithm 8.
- Subsection 6.3 (line 1679): box support `boxFinset` and diagonal sum `diagSetAddHigher`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_16105

/-! ### Higher-Order Diagonal Shifts and Support Embeddings -/

section HigherDiagSupports

/-- Higher-order diagonal translation $s \mapsto (s_1 + \ell, \dots, s_m + \ell)$. -/
def diagShiftHigher {m : ℕ} (s : Fin m → ℕ) (ℓ : ℕ) : Fin m → ℕ :=
  fun j ↦ s j + ℓ

lemma diagShiftHigher_def {m : ℕ} (s : Fin m → ℕ) (ℓ : ℕ) :
    diagShiftHigher s ℓ = fun j ↦ s j + ℓ := by rfl

@[simp, grind =] lemma diagShiftHigher_apply {m : ℕ} (s : Fin m → ℕ) (ℓ : ℕ) (j : Fin m) :
    diagShiftHigher s ℓ j = s j + ℓ := by rfl

@[simp] lemma diagShiftHigher_zero {m : ℕ} (s : Fin m → ℕ) :
    diagShiftHigher s 0 = s := by
  ext j
  simp [diagShiftHigher_apply]

lemma diagShiftHigher_add {m : ℕ} (s : Fin m → ℕ) (ℓ₁ ℓ₂ : ℕ) :
    diagShiftHigher (diagShiftHigher s ℓ₁) ℓ₂ = diagShiftHigher s (ℓ₁ + ℓ₂) := by
  ext j
  simp [diagShiftHigher_apply, add_assoc]

lemma diagShiftHigher_injective {m : ℕ} (ℓ : ℕ) :
    Function.Injective (fun s : Fin m → ℕ ↦ diagShiftHigher s ℓ) := by
  intro a b h
  ext j
  have hj := congr_fun h j
  simp only [diagShiftHigher_apply] at hj
  omega

/-- Higher-order setwise diagonal sum $\mathcal{S}_f + \mathcal{S}_V =
\{s + (\ell, \dots, \ell) \mid s \in \mathcal{S}_f,\; \ell \in \mathcal{S}_V\}$. -/
def diagSetAddHigher {m : ℕ} (Sf : Finset (Fin m → ℕ)) (SV : Finset ℕ) :
    Finset (Fin m → ℕ) :=
  Sf.biUnion fun s ↦ SV.image fun ℓ ↦ diagShiftHigher s ℓ

lemma diagSetAddHigher_def {m : ℕ} (Sf : Finset (Fin m → ℕ)) (SV : Finset ℕ) :
    diagSetAddHigher Sf SV = Sf.biUnion (fun s ↦ SV.image (fun ℓ ↦ diagShiftHigher s ℓ)) := by
  rfl

@[simp, grind =] lemma mem_diagSetAddHigher {m : ℕ} {Sf : Finset (Fin m → ℕ)}
    {SV : Finset ℕ} {t : Fin m → ℕ} :
    t ∈ diagSetAddHigher Sf SV ↔ ∃ s ∈ Sf, ∃ ℓ ∈ SV, diagShiftHigher s ℓ = t := by
  simp [diagSetAddHigher_def]

/-- Embedding of a finset of `Fin m → Fin n` into `Fin m → ℕ`. -/
def embedNatHigher {m n : ℕ} (S : Finset (Fin m → Fin n)) : Finset (Fin m → ℕ) :=
  S.image fun p j ↦ (p j).1

theorem embedNatHigher_def {m n : ℕ} (S : Finset (Fin m → Fin n)) :
    embedNatHigher S = S.image (fun p j ↦ (p j).1) := by rfl

@[simp, grind =] lemma mem_embedNatHigher {m n : ℕ} (S : Finset (Fin m → Fin n))
    (x : Fin m → ℕ) :
    x ∈ embedNatHigher S ↔ ∃ p ∈ S, (fun j ↦ (p j).1) = x := by
  rw [embedNatHigher_def, Finset.mem_image]

lemma embedNatHigher_mono {m n : ℕ} {S₁ S₂ : Finset (Fin m → Fin n)} (h : S₁ ⊆ S₂) :
    embedNatHigher S₁ ⊆ embedNatHigher S₂ := by
  intro x hx
  rcases (mem_embedNatHigher S₁ x).mp hx with ⟨p, hp, rfl⟩
  exact (mem_embedNatHigher S₂ _).mpr ⟨p, h hp, rfl⟩

lemma lt_of_mem_embedNatHigher {m n : ℕ} {S : Finset (Fin m → Fin n)} {x : Fin m → ℕ}
    (hx : x ∈ embedNatHigher S) (j : Fin m) : x j < n := by
  rcases (mem_embedNatHigher S x).mp hx with ⟨p, _, rfl⟩
  exact (p j).isLt

/-- Finset box $\llbracket 0, \mu \rrbracket^m \subseteq \mathrm{Fin}\,m \to \mathbb{N}$. -/
def boxFinset (m μ : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.Iic μ

theorem boxFinset_def (m μ : ℕ) :
    boxFinset m μ = Fintype.piFinset (fun _ : Fin m ↦ Finset.Iic μ) := by rfl

@[simp, grind =] lemma mem_boxFinset {m μ : ℕ} (s : Fin m → ℕ) :
    s ∈ boxFinset m μ ↔ ∀ j : Fin m, s j ≤ μ := by
  simp [boxFinset_def]

lemma card_boxFinset (m μ : ℕ) : (boxFinset m μ).card = (μ + 1) ^ m := by
  rw [boxFinset_def, Fintype.card_piFinset]
  simp [Nat.card_Iic]

lemma embedNatHigher_boxSupport {m n : ℕ} {μ : ℕ} (hμ : μ < n) :
    embedNatHigher (boxSupport (n := n) (fun _ : Fin m ↦ μ)) = boxFinset m μ := by
  ext s
  simp only [mem_embedNatHigher, mem_boxSupport, mem_boxFinset]
  constructor
  · rintro ⟨p, hp, rfl⟩ j
    exact hp j
  · intro hs
    exact ⟨fun j ↦ ⟨s j, lt_of_le_of_lt (hs j) hμ⟩, hs, rfl⟩

/-- Restriction of $\mathcal{S} + \llbracket 0, t \rrbracket$ to `Fin m → Fin n`. -/
def diagSetAddFinHigher (m n : ℕ) (S : Finset (Fin m → Fin n)) (t : ℕ) :
    Finset (Fin m → Fin n) :=
  Finset.univ.filter fun p : Fin m → Fin n ↦
    (fun j ↦ (p j).1) ∈ diagSetAddHigher (embedNatHigher S) (Finset.Iic t)

theorem diagSetAddFinHigher_def (m n : ℕ) (S : Finset (Fin m → Fin n)) (t : ℕ) :
    diagSetAddFinHigher m n S t = Finset.univ.filter
      (fun p : Fin m → Fin n ↦
        (fun j ↦ (p j).1) ∈ diagSetAddHigher (embedNatHigher S) (Finset.Iic t)) := by rfl

@[simp, grind =] lemma mem_diagSetAddFinHigher {m n : ℕ} (S : Finset (Fin m → Fin n)) (t : ℕ)
    (p : Fin m → Fin n) :
    p ∈ diagSetAddFinHigher m n S t ↔
      (fun j ↦ (p j).1) ∈ diagSetAddHigher (embedNatHigher S) (Finset.Iic t) := by
  simp [diagSetAddFinHigher_def]

lemma embedNatHigher_diagSetAddFinHigher_eq {m n : ℕ} {S : Finset (Fin m → Fin n)} {t : ℕ}
    (hbound : ∀ s ∈ S, ∀ j : Fin m, (s j).1 + t < n) :
    embedNatHigher (diagSetAddFinHigher m n S t) =
      diagSetAddHigher (embedNatHigher S) (Finset.Iic t) := by
  ext x
  simp only [mem_embedNatHigher, mem_diagSetAddFinHigher]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hx
    rcases mem_diagSetAddHigher.mp hx with ⟨i, hi, r, hr, hshift⟩
    rcases (mem_embedNatHigher S i).mp hi with ⟨s, hs, rfl⟩
    have hr_le : r ≤ t := Finset.mem_Iic.mp hr
    have hx_lt : ∀ j : Fin m, x j < n := fun j ↦ by
      have hj := congr_fun hshift j
      rw [diagShiftHigher_apply] at hj
      have hb := hbound s hs j
      omega
    exact ⟨fun j ↦ ⟨x j, hx_lt j⟩, hx, rfl⟩

end HigherDiagSupports

/-! ### Frobenius Powers and Symbolic Left Composition (`compMulti`) -/

section SymbolicCompMulti

variable (F : Type*) [Field F] [Fintype F] {L : Type*} [Field L] [Algebra F L]

private lemma add_pow_card_pow_multi (k : ℕ) (x y : L) :
    (x + y) ^ (Fintype.card F ^ k) =
      x ^ (Fintype.card F ^ k) + y ^ (Fintype.card F ^ k) := by
  have h := map_add (FiniteField.frobeniusAlgHom F L ^ k) x y
  simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h

/-- The $\ell$-th Frobenius power $P(X_1, \dots, X_m)^{q^\ell}$ of a multilinearised
$q$-polynomial $P \in \mathscr{M}_{q, L}[X_1, \dots, X_m]$. -/
noncomputable def frobPowMulti {m : ℕ} (ℓ : ℕ) :
    MultilinearizedPoly m L →+ MultilinearizedPoly m L :=
  (Finsupp.mapRange.addMonoidHom (FiniteField.frobeniusAlgHom F L ^ ℓ).toAddMonoidHom).comp
    (Finsupp.mapDomain.addMonoidHom (fun s : Fin m → ℕ ↦ diagShiftHigher s ℓ))

variable {F}

@[simp] lemma frobPowMulti_single {m : ℕ} (ℓ : ℕ) (s : Fin m → ℕ) (c : L) :
    frobPowMulti F ℓ (Finsupp.single s c) =
      Finsupp.single (diagShiftHigher s ℓ) (c ^ (Fintype.card F ^ ℓ)) := by
  simp [frobPowMulti, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma frobPowMulti_apply {m : ℕ} (ℓ : ℕ) (P : MultilinearizedPoly m L) (t : Fin m → ℕ) :
    frobPowMulti F ℓ P t =
      if ∀ j : Fin m, ℓ ≤ t j then P (fun j ↦ t j - ℓ) ^ (Fintype.card F ^ ℓ) else 0 := by
  induction P using Finsupp.induction_linear with
  | zero =>
    simp [zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)]
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, Finsupp.add_apply, h₁, h₂, Finsupp.add_apply]
    split_ifs with h
    · exact (add_pow_card_pow_multi F ℓ _ _).symm
    · simp
  | single s c =>
    rw [frobPowMulti_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : diagShiftHigher s ℓ = t
    · subst h1
      simp
    · simp only [h1, ↓reduceIte]
      split_ifs with h2 h3
      · exfalso
        apply h1
        ext j
        have hj := congr_fun h3 j
        have h2j := h2 j
        simp only [diagShiftHigher_apply]
        omega
      · exact (zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)).symm
      · rfl

variable (F) in
/-- External left composition $(V(Z), P(X_1, \dots, X_m)) \mapsto V(P(X_1, \dots, X_m))$ on
multilinearised $q$-polynomials. -/
noncomputable def compMulti {m : ℕ} (V : LinearizedPoly L)
    (P : MultilinearizedPoly m L) : MultilinearizedPoly m L :=
  V.sum fun ℓ v_ℓ ↦ v_ℓ • frobPowMulti F ℓ P

theorem compMulti_def {m : ℕ} (V : LinearizedPoly L) (P : MultilinearizedPoly m L) :
    compMulti F V P = V.sum fun ℓ v_ℓ ↦ v_ℓ • frobPowMulti F ℓ P := by rfl

@[simp] lemma compMulti_zero_left {m : ℕ} (P : MultilinearizedPoly m L) :
    compMulti F (0 : LinearizedPoly L) P = 0 := by
  simp [compMulti]

@[simp] lemma compMulti_zero_right {m : ℕ} (V : LinearizedPoly L) :
    compMulti F V (0 : MultilinearizedPoly m L) = 0 := by
  simp [compMulti]

lemma compMulti_add_left {m : ℕ} (V₁ V₂ : LinearizedPoly L) (P : MultilinearizedPoly m L) :
    compMulti F (V₁ + V₂) P = compMulti F V₁ P + compMulti F V₂ P := by
  simp only [compMulti]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul L _) (fun _ _ _ ↦ add_smul _ _ _)

lemma compMulti_add_right {m : ℕ} (V : LinearizedPoly L)
    (P₁ P₂ : MultilinearizedPoly m L) :
    compMulti F V (P₁ + P₂) = compMulti F V P₁ + compMulti F V P₂ := by
  simp only [compMulti, map_add, smul_add, Finsupp.sum]
  exact Finset.sum_add_distrib

@[simp] lemma compMulti_single_left {m : ℕ} (ℓ : ℕ) (v : L)
    (P : MultilinearizedPoly m L) :
    compMulti F (Finsupp.single ℓ v) P = v • frobPowMulti F ℓ P := by
  simp [compMulti]

@[simp] lemma frobPowMulti_zero {m : ℕ} (P : MultilinearizedPoly m L) :
    frobPowMulti F 0 P = P := by
  ext t
  simp [frobPowMulti_apply]

theorem compMulti_one_left {m : ℕ} (P : MultilinearizedPoly m L) :
    compMulti F (Finsupp.single 0 1) P = P := by
  simp

theorem compMulti_apply {m : ℕ} (V : LinearizedPoly L) (f : MultilinearizedPoly m L)
    (t : Fin m → ℕ) :
    compMulti F V f t =
      ∑ ℓ ∈ V.support.filter (fun ℓ ↦ ∀ j : Fin m, ℓ ≤ t j),
        V ℓ * f (fun j ↦ t j - ℓ) ^ (Fintype.card F ^ ℓ) := by
  classical
  rw [compMulti, Finsupp.sum]
  have hsum : (∑ ℓ ∈ V.support, V ℓ • frobPowMulti F ℓ f) t =
      ∑ ℓ ∈ V.support, (V ℓ • frobPowMulti F ℓ f) t :=
    map_sum (Finsupp.applyAddHom t) (fun ℓ ↦ V ℓ • frobPowMulti F ℓ f) V.support
  rw [hsum]
  simp only [Finsupp.smul_apply, smul_eq_mul, frobPowMulti_apply, mul_ite, mul_zero,
    ← Finset.sum_filter]

theorem supp_compMulti_subset {m : ℕ} {V : LinearizedPoly L} {f : MultilinearizedPoly m L}
    {SV : Finset ℕ} {Sf : Finset (Fin m → ℕ)} (hV : V.support ⊆ SV) (hf : f.support ⊆ Sf) :
    (compMulti F V f).support ⊆ diagSetAddHigher Sf SV := by
  classical
  intro t ht
  rw [Finsupp.mem_support_iff, compMulti_apply] at ht
  obtain ⟨ℓ, hℓ_filt, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rcases Finset.mem_filter.mp hℓ_filt with ⟨hℓV, hℓ_le⟩
  have hf_ne : f (fun j ↦ t j - ℓ) ≠ 0 := fun h0 ↦
    hterm (by rw [h0, zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero])
  rw [mem_diagSetAddHigher]
  refine ⟨fun j ↦ t j - ℓ, hf (Finsupp.mem_support_iff.mpr hf_ne), ℓ, hV hℓV, ?_⟩
  ext j
  simp [diagShiftHigher_apply, Nat.sub_add_cancel (hℓ_le j)]

theorem compMulti_apply_eq_sum {m : ℕ} {V : LinearizedPoly L} {f : MultilinearizedPoly m L}
    {SV : Finset ℕ} {Sf : Finset (Fin m → ℕ)}
    (hV : V.support ⊆ SV) (hf : f.support ⊆ Sf) (t : Fin m → ℕ) :
    compMulti F V f t =
      ∑ ℓ ∈ SV.filter (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ t j) ∧ (fun j ↦ t j - ℓ) ∈ Sf),
        V ℓ * f (fun j ↦ t j - ℓ) ^ (Fintype.card F ^ ℓ) := by
  classical
  rw [compMulti_apply]
  have h1 :
      (∑ ℓ ∈ V.support.filter (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ t j) ∧ (fun j ↦ t j - ℓ) ∈ Sf),
        V ℓ * f (fun j ↦ t j - ℓ) ^ (Fintype.card F ^ ℓ)) =
      ∑ ℓ ∈ V.support.filter (fun ℓ ↦ ∀ j : Fin m, ℓ ≤ t j),
        V ℓ * f (fun j ↦ t j - ℓ) ^ (Fintype.card F ^ ℓ) := by
    refine Finset.sum_subset (fun ℓ hℓ ↦ ?_) (fun ℓ hℓ hnot ↦ ?_)
    · rcases Finset.mem_filter.mp hℓ with ⟨hVℓ, h1, _⟩
      exact Finset.mem_filter.mpr ⟨hVℓ, h1⟩
    · rcases Finset.mem_filter.mp hℓ with ⟨hVℓ, h1⟩
      have hnotSf : (fun j ↦ t j - ℓ) ∉ Sf := fun hSf ↦
        hnot (Finset.mem_filter.mpr ⟨hVℓ, h1, hSf⟩)
      have hf0 : f (fun j ↦ t j - ℓ) = 0 :=
        Finsupp.notMem_support_iff.mp (fun hsupp ↦ hnotSf (hf hsupp))
      rw [hf0, zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero]
  rw [← h1]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hV) (fun ℓ hℓ hnot ↦ ?_)
  rcases Finset.mem_filter.mp hℓ with ⟨_, h1, hSf⟩
  have hnotV : ℓ ∉ V.support := fun hVℓ ↦ hnot (Finset.mem_filter.mpr ⟨hVℓ, h1, hSf⟩)
  rw [Finsupp.notMem_support_iff.mp hnotV, zero_mul]

/-- Evaluation compatibility for `compMulti`: $(V \circ P)(x) = V(P(x))$. -/
theorem evalMultilinear_compMulti {m : ℕ} (V : LinearizedPoly L)
    (P : MultilinearizedPoly m L) (x : Fin m → L) :
    evalMultilinear F (compMulti F V P) x = evalUniLinearMap F V (evalMultilinear F P x) := by
  induction V using Finsupp.induction_linear with
  | zero => simp
  | add V₁ V₂ h₁ h₂ =>
    rw [compMulti_add_left, evalMultilinear_add, evalUniLinearMap_add, LinearMap.add_apply, h₁, h₂]
  | single ℓ v =>
    rw [compMulti_single_left, evalUniLinearMap_single]
    induction P using Finsupp.induction_linear with
    | zero => simp [zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero)]
    | add P₁ P₂ hP₁ hP₂ =>
      rw [map_add, smul_add, evalMultilinear_add, evalMultilinear_add,
        hP₁, hP₂, add_pow_card_pow_multi F, mul_add]
    | single s c =>
      rw [frobPowMulti_single, Finsupp.smul_single, smul_eq_mul, evalMultilinear_single,
        evalMultilinear_single, mul_pow, mul_assoc]
      congr 1
      have hprod : ∏ j : Fin m, x j ^ (Fintype.card F ^ diagShiftHigher s ℓ j) =
          (∏ j : Fin m, x j ^ (Fintype.card F ^ s j)) ^ (Fintype.card F ^ ℓ) := by
        rw [← Finset.prod_pow (M := L)]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [diagShiftHigher_apply, pow_add, pow_mul]
      rw [hprod]

end SymbolicCompMulti

/-! ### Higher-Order Left Factorisation Algorithm -/

section HigherLeftFactorization

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- Higher-order generalization of Equation (24): if $V \ne 0$, $\mathrm{Supp}(f) \subseteq
\mathcal{S}$, and $N = V \circ f$, then every coefficient $f_s$ ($s \in \mathcal{S}$) satisfies
the recursive inverse-Frobenius formula along diagonals. -/
theorem coeff_eq_invFrobPow_of_compMulti {m : ℕ} {S : Finset (Fin m → ℕ)}
    {V : LinearizedPoly L} {f N : MultilinearizedPoly m L}
    (hV : V ≠ 0) (hf : f.support ⊆ S) (hN : N = compMulti F V f)
    {s : Fin m → ℕ} (hs : s ∈ S) :
    let ℓmin := minQDeg V
    let t := qDeg V
    f s = invFrobPow F ℓmin ((V ℓmin)⁻¹ *
      (N (fun j ↦ s j + ℓmin) -
        ∑ ℓ ∈ (Finset.Icc (ℓmin + 1) t).filter
          (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + ℓmin) ∧ (fun j ↦ s j + ℓmin - ℓ) ∈ S),
          V ℓ * (f (fun j ↦ s j + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ))) := by
  intro ℓmin t
  have hV_sub : V.support ⊆ Finset.Icc ℓmin t := fun ℓ hℓ ↦
    Finset.mem_Icc.mpr ⟨minQDeg_le_of_mem_support hℓ, le_qDeg_of_mem_support hℓ⟩
  have hN_apply : N (fun j ↦ s j + ℓmin) =
      ∑ ℓ ∈ (Finset.Icc ℓmin t).filter
        (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + ℓmin) ∧ (fun j ↦ s j + ℓmin - ℓ) ∈ S),
        V ℓ * (f (fun j ↦ s j + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ) := by
    rw [hN]
    exact compMulti_apply_eq_sum hV_sub hf (fun j ↦ s j + ℓmin)
  let A : Finset ℕ := (Finset.Icc ℓmin t).filter
    (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + ℓmin) ∧ (fun j ↦ s j + ℓmin - ℓ) ∈ S)
  let B : Finset ℕ := (Finset.Icc (ℓmin + 1) t).filter
    (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + ℓmin) ∧ (fun j ↦ s j + ℓmin - ℓ) ∈ S)
  have hℓmin_mem : ℓmin ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, minQDeg_le_qDeg⟩, ?_⟩
    refine ⟨fun j ↦ Nat.le_add_left _ _, ?_⟩
    simpa [Nat.add_sub_cancel] using hs
  have hAer : A.erase ℓmin = B := by
    ext ℓ
    simp only [Finset.mem_erase, A, B, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, ⟨hle, hle_t⟩, hrest⟩
      exact ⟨⟨by omega, hle_t⟩, hrest⟩
    · rintro ⟨⟨hle, hle_t⟩, hrest⟩
      exact ⟨by omega, ⟨by omega, hle_t⟩, hrest⟩
  have hsplit := Finset.add_sum_erase A
    (fun ℓ ↦ V ℓ * (f (fun j ↦ s j + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ)) hℓmin_mem
  rw [hAer] at hsplit
  have hN_eq : N (fun j ↦ s j + ℓmin) =
      V ℓmin * (f s) ^ (Fintype.card F ^ ℓmin) +
        ∑ ℓ ∈ B, V ℓ * (f (fun j ↦ s j + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ) := by
    rw [hN_apply, ← hsplit]
    simp
  have hV_ne : V ℓmin ≠ 0 := coeff_minQDeg_ne_zero hV
  have hpow : (f s) ^ (Fintype.card F ^ ℓmin) =
      (V ℓmin)⁻¹ * (N (fun j ↦ s j + ℓmin) -
        ∑ ℓ ∈ B, V ℓ * (f (fun j ↦ s j + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ)) := by
    rw [hN_eq, add_sub_cancel_right, inv_mul_cancel_left₀ hV_ne]
  rw [← hpow, invFrobPow_pow_card_pow]

variable (F) in
private noncomputable def algHigherLeftFactorCoeff {m : ℕ} [NeZero m]
    (S : Finset (Fin m → ℕ)) (V : LinearizedPoly L) (N : MultilinearizedPoly m L)
    (s : Fin m → ℕ) : L :=
  let ℓmin := minQDeg V
  let t := qDeg V
  if s ∈ S then
    invFrobPow F ℓmin ((V ℓmin)⁻¹ *
      (N (fun j ↦ s j + ℓmin) -
        ∑ ℓ ∈ ((Finset.Icc (ℓmin + 1) t).filter
          (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + ℓmin) ∧
            (fun j ↦ s j + ℓmin - ℓ) ∈ S)).attach,
          V ℓ.1 * (algHigherLeftFactorCoeff S V N
            (fun j ↦ s j + ℓmin - ℓ.1)) ^ (Fintype.card F ^ ℓ.1)))
  else 0
termination_by s 0
decreasing_by
  have hmem := Finset.mem_filter.mp ℓ.2
  have hIcc := Finset.mem_Icc.mp hmem.1
  have h0 := hmem.2.1 0
  omega

private lemma algHigherLeftFactorCoeff_eq {m : ℕ} [NeZero m]
    (S : Finset (Fin m → ℕ)) (V : LinearizedPoly L) (N : MultilinearizedPoly m L)
    {s : Fin m → ℕ} (hs : s ∈ S) :
    let ℓmin := minQDeg V
    let t := qDeg V
    algHigherLeftFactorCoeff F S V N s =
      invFrobPow F ℓmin ((V ℓmin)⁻¹ *
        (N (fun j ↦ s j + ℓmin) -
          ∑ ℓ ∈ (Finset.Icc (ℓmin + 1) t).filter
            (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + ℓmin) ∧ (fun j ↦ s j + ℓmin - ℓ) ∈ S),
            V ℓ * (algHigherLeftFactorCoeff F S V N
              (fun j ↦ s j + ℓmin - ℓ)) ^ (Fintype.card F ^ ℓ))) := by
  intro ℓmin t
  dsimp only [ℓmin, t]
  conv_lhs => rw [algHigherLeftFactorCoeff]
  simp only [hs, ↓reduceIte]
  congr 2
  rw [Finset.sum_attach
    ((Finset.Icc (minQDeg V + 1) (qDeg V)).filter
      (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + minQDeg V) ∧ (fun j ↦ s j + minQDeg V - ℓ) ∈ S))
    (fun ℓ ↦ V ℓ * (algHigherLeftFactorCoeff F S V N
      (fun j ↦ s j + minQDeg V - ℓ)) ^ (Fintype.card F ^ ℓ))]

variable (F) in
/-- Higher-order left-factorisation algorithm (Algorithm 8 generalized to $m$ variables, used in
Algorithm 7 at line 1650): recovers $f \in \mathscr{M}_{q, L}[X_1, \dots, X_m]$ supported on
$\mathcal{S}$ from $N = V \circ f$. -/
noncomputable def algHigherLeftFactor {m : ℕ} [NeZero m] (S : Finset (Fin m → ℕ))
    (V : LinearizedPoly L) (N : MultilinearizedPoly m L) : MultilinearizedPoly m L := by
  classical
  exact if V = 0 ∨ N = 0 then 0
  else
    Finsupp.onFinset S (fun s ↦ if s ∈ S then algHigherLeftFactorCoeff F S V N s else 0)
      fun _ hs ↦ by_contra fun hnot ↦ hs (by simp [hnot])

@[simp] lemma algHigherLeftFactor_zero_left {m : ℕ} [NeZero m] (S : Finset (Fin m → ℕ))
    (N : MultilinearizedPoly m L) : algHigherLeftFactor F S 0 N = 0 := by
  classical
  change (if (0 : LinearizedPoly L) = 0 ∨ N = 0 then 0 else _) = 0
  simp

@[simp] lemma algHigherLeftFactor_zero_right {m : ℕ} [NeZero m] (S : Finset (Fin m → ℕ))
    (V : LinearizedPoly L) : algHigherLeftFactor F S V 0 = 0 := by
  classical
  change (if V = 0 ∨ (0 : MultilinearizedPoly m L) = 0 then 0 else _) = 0
  simp

private lemma algHigherLeftFactorCoeff_compMulti {m : ℕ} [NeZero m] {S : Finset (Fin m → ℕ)}
    {V : LinearizedPoly L} {f : MultilinearizedPoly m L} (hV : V ≠ 0) (hf : f.support ⊆ S) :
    ∀ s ∈ S, algHigherLeftFactorCoeff F S V (compMulti F V f) s = f s := by
  suffices h : ∀ k : ℕ, ∀ s : Fin m → ℕ, s 0 < k → s ∈ S →
      algHigherLeftFactorCoeff F S V (compMulti F V f) s = f s from
    fun s hs ↦ h (s 0 + 1) s (Nat.lt_succ_self (s 0)) hs
  intro k
  induction k with
  | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ k ih =>
    intro s hs_lt hs
    rw [algHigherLeftFactorCoeff_eq S V (compMulti F V f) hs]
    have hsum :
        (∑ ℓ ∈ (Finset.Icc (minQDeg V + 1) (qDeg V)).filter
          (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + minQDeg V) ∧
            (fun j ↦ s j + minQDeg V - ℓ) ∈ S),
          V ℓ * (algHigherLeftFactorCoeff F S V (compMulti F V f)
            (fun j ↦ s j + minQDeg V - ℓ)) ^ (Fintype.card F ^ ℓ)) =
        ∑ ℓ ∈ (Finset.Icc (minQDeg V + 1) (qDeg V)).filter
          (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + minQDeg V) ∧
            (fun j ↦ s j + minQDeg V - ℓ) ∈ S),
          V ℓ * (f (fun j ↦ s j + minQDeg V - ℓ)) ^ (Fintype.card F ^ ℓ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hfilt := Finset.mem_filter.mp hℓ
      have hIcc := Finset.mem_Icc.mp hfilt.1
      have h0 := hfilt.2.1 0
      have hlt : (fun j ↦ s j + minQDeg V - ℓ) 0 < k := by
        change s 0 + minQDeg V - ℓ < k
        omega
      rw [ih (fun j ↦ s j + minQDeg V - ℓ) hlt hfilt.2.2]
    rw [hsum, ← coeff_eq_invFrobPow_of_compMulti hV hf rfl hs]

/-- Exact left factorisation soundness: for $m \ge 1$, $V \ne 0$, and $\mathrm{Supp}(f)
\subseteq \mathcal{S}$, `algHigherLeftFactor F S V (compMulti F V f) = f`. -/
theorem algHigherLeftFactor_compMulti {m : ℕ} [NeZero m] (S : Finset (Fin m → ℕ))
    {V : LinearizedPoly L} {f : MultilinearizedPoly m L} (hV : V ≠ 0) (hf : f.support ⊆ S) :
    algHigherLeftFactor F S V (compMulti F V f) = f := by
  classical
  by_cases hN : compMulti F V f = 0
  · rw [hN, algHigherLeftFactor_zero_right]
    by_contra hf_ne
    obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hf_ne)
    have hsum : ∀ k : ℕ, ∀ s : Fin m → ℕ, s 0 < k → s ∈ S → f s = 0 := by
      intro k
      induction k with
      | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
      | succ k ih =>
        intro s hsk hs
        have hc := coeff_eq_invFrobPow_of_compMulti hV hf hN.symm hs
        have hzero :
            (∑ ℓ ∈ (Finset.Icc (minQDeg V + 1) (qDeg V)).filter
              (fun ℓ ↦ (∀ j : Fin m, ℓ ≤ s j + minQDeg V) ∧
                (fun j ↦ s j + minQDeg V - ℓ) ∈ S),
              V ℓ * (f (fun j ↦ s j + minQDeg V - ℓ)) ^ (Fintype.card F ^ ℓ)) = 0 := by
          refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
          have hfilt := Finset.mem_filter.mp hℓ
          have hIcc := Finset.mem_Icc.mp hfilt.1
          have h0 := hfilt.2.1 0
          have hlt : (fun j ↦ s j + minQDeg V - ℓ) 0 < k := by
            change s 0 + minQDeg V - ℓ < k
            omega
          rw [ih (fun j ↦ s j + minQDeg V - ℓ) hlt hfilt.2.2,
            zero_pow (pow_ne_zero ℓ Fintype.card_ne_zero), mul_zero]
        rw [hc]
        simp [hzero]
    exact Finsupp.mem_support_iff.mp hs₀ (hsum (s₀ 0 + 1) s₀ (Nat.lt_succ_self _) (hf hs₀))
  · have hcond : ¬ (V = 0 ∨ compMulti F V f = 0) := by push Not; exact ⟨hV, hN⟩
    ext s
    change (if V = 0 ∨ compMulti F V f = 0 then (0 : MultilinearizedPoly m L) else _) s = f s
    rw [ite_eq_right hcond, Finsupp.onFinset_apply]
    by_cases hs : s ∈ S
    · rw [ite_eq_left hs]
      exact algHigherLeftFactorCoeff_compMulti hV hf s hs
    · rw [ite_eq_right hs]
      exact (Finsupp.notMem_support_iff.mp fun hsupp ↦ hs (hf hsupp)).symm

end HigherLeftFactorization

end Papers.arxiv_2604_16105
