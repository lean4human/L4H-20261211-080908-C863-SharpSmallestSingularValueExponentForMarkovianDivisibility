import Target

open Matrix Finset NormedSpace Filter Set
open scoped Topology Matrix.Norms.Operator

abbrev CM (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev CI (d : ℕ) := Fin d × Fin d
abbrev CS (d : ℕ) := Matrix (CI d) (CI d) ℂ

variable {d : ℕ}

noncomputable def cR := (1 + Real.sqrt 2) / 2

lemma cR_pos : 0 < cR := by unfold cR; positivity

noncomputable def cIP (X Y : CM d) : ℝ := (Xᴴ * Y).trace.re
noncomputable def cCost (V : CM d) := (d:ℝ) * cIP V V - Complex.normSq V.trace

noncomputable def cJ (V X : CM d) :=
  V * X * Vᴴ - (1/2:ℂ) • ((Vᴴ * V) * X + X * (Vᴴ * V))

lemma cIP_sum (X Y : CM d) :
    cIP X Y = ∑ i, ∑ j, (star (X i j) * Y i j).re := by
  unfold cIP
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]

lemma cIP_self (X : CM d) : cIP X X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  rw [cIP_sum]
  simp only [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

lemma cIP_nonneg (X : CM d) : 0 ≤ cIP X X := by
  rw [cIP_self]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma cTrace (X : CM d) : (Xᴴ * X).trace = (cIP X X : ℂ) := by
  rw [cIP_self]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.star_def, mul_comm, Complex.mul_conj]
  rw [Finset.sum_comm]

lemma cOff (V : CM d) :
    (d:ℝ) * (∑ i, ∑ j ∈ univ.erase i, Complex.normSq (V i j)) ≤ cCost V := by
  have h : Complex.normSq V.trace ≤ (d:ℝ) * ∑ i, Complex.normSq (V i i) := by
    rw [Complex.normSq_eq_norm_sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ
      (fun i => V i i)) 2).trans ?_
    simpa [Complex.sq_norm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d => (1:ℝ)) (fun i => ‖V i i‖)
  have he : cIP V V = (∑ i, Complex.normSq (V i i)) +
      (∑ i, ∑ j ∈ univ.erase i, Complex.normSq (V i j)) := by
    rw [cIP_self, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [cCost, he]
  linarith

lemma cCost_nonneg (V : CM d) : 0 ≤ cCost V :=
  le_trans (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _)) (cOff V)

noncomputable def cDiag (x : Fin d → ℝ) : CM d := diagonal fun i => (x i : ℂ)

lemma cDiag_self (x : Fin d → ℝ) : cIP (cDiag x) (cDiag x) = ∑ i, x i ^ 2 := by
  rw [cIP_self]
  simp [cDiag, Matrix.diagonal_apply, apply_ite Complex.normSq, sq]

lemma cDiag_J (V : CM d) (x : Fin d → ℝ) :
    cIP (cDiag x) (cJ V (cDiag x)) =
      ∑ i, ∑ j, Complex.normSq (V i j) * (x i*x j - x j^2) := by
  have he (i : Fin d) :
      (cJ V (cDiag x)) i i = (∑ j, (Complex.normSq (V i j) : ℂ) * x j) -
        ∑ j, (Complex.normSq (V j i) : ℂ) * x i := by
    unfold cJ
    simp only [cDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.mul_diagonal, Complex.star_def]
    have hl (j : Fin d) : V i j * (x j : ℂ) * (starRingEnd ℂ) (V i j) =
        (Complex.normSq (V i j) : ℂ) * x j := by rw [← Complex.mul_conj]; ring
    have hr (j : Fin d) : (starRingEnd ℂ) (V j i) * V j i =
        (Complex.normSq (V j i) : ℂ) := by rw [mul_comm, Complex.mul_conj]
    simp only [hl, hr, ← Finset.sum_mul]
    ring
  have hr (i : Fin d) : ∑ j, (star (cDiag x i j) * cJ V (cDiag x) i j).re =
      ∑ j, (Complex.normSq (V i j) * (x i*x j) - Complex.normSq (V j i) * x i^2) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [he, cDiag, Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
      simp only [mul_sub, Finset.mul_sum, Complex.sub_re, Complex.re_sum,
        Finset.sum_sub_distrib, Complex.re_ofReal_mul, Complex.ofReal_re]
      congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring
    · intro j _ hj
      simp [cDiag, Ne.symm hj]
  rw [cIP_sum]
  simp only [hr, mul_sub, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

lemma cPair (a b : ℝ) : b^2-a*b ≤ cR*(a^2+b^2) := by
  have h : cR^2-cR = 1/4 := by
    unfold cR
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply le_of_mul_le_mul_left _ cR_pos
  nlinarith only [sq_nonneg (cR*a + b/2), congrArg (fun r => r*b^2) h]

lemma cDiagonalBound (V : CM d) (x : Fin d → ℝ) :
    -(d:ℝ) * cIP (cDiag x) (cJ V (cDiag x)) ≤ cCost V * cR * cIP (cDiag x) (cDiag x) := by
  rw [cDiag_J, cDiag_self]
  have h (i j : Fin d) (hij : j ≠ i) : x j^2 - x i*x j ≤ cR * ∑ k, x k^2 := by
    refine (cPair _ _).trans (mul_le_mul_of_nonneg_left ?_ cR_pos.le)
    rw [← Finset.add_sum_erase _ (fun k => x k^2) (Finset.mem_univ i)]
    exact add_le_add le_rfl (Finset.single_le_sum (fun k _ => sq_nonneg (x k))
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩))
  have hs (i : Fin d) :
      -(∑ j, Complex.normSq (V i j) * (x i*x j - x j^2)) ≤
      (∑ j ∈ univ.erase i, Complex.normSq (V i j)) * (cR * ∑ k, x k^2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sq, sub_self, mul_zero, zero_add,
      ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply sum_le_sum
    intro j hj
    rw [← mul_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left (h i j (Finset.mem_erase.mp hj).1) (Complex.normSq_nonneg _)
  have g := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at g
  have t := mul_le_mul_of_nonneg_right (cOff V)
    (mul_nonneg cR_pos.le (sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (x i)))
  linarith only [t, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

lemma cHermBound (V X : CM d) (hx : X.IsHermitian) :
    -(d:ℝ) * cIP X (cJ V X) ≤ cCost V * cR * cIP X X := by
  let U := hx.eigenvectorUnitary
  let E := Unitary.conjStarAlgAut ℂ (CM d) U
  let D := cDiag hx.eigenvalues
  have he : X = E D := hx.spectral_theorem
  have tr (A : CM d) : (E A).trace = A.trace := by
    change (U.val * A * star U.val).trace = _
    rw [Matrix.trace_mul_cycle, U.property.1, one_mul]
  have ip (A B : CM d) : cIP (E A) (E B) = cIP A B := by
    unfold cIP
    change (star (E A) * E B).trace.re = _
    rw [← map_star, ← map_mul, tr]
    rfl
  have cost (A : CM d) : cCost (E A) = cCost A := by simp only [cCost, ip, tr]
  have j (A B : CM d) : cJ (E A) (E B) = E (cJ A B) := by
    unfold cJ
    simp only [map_sub, map_mul, map_smul, map_add, ← Matrix.star_eq_conjTranspose, map_star]
  obtain ⟨W,hw⟩ := E.surjective V
  change E W = V at hw
  rw [he, ← hw, j, ip, ip, cost]
  exact cDiagonalBound W _

lemma cIP_adj (X Y : CM d) : cIP Xᴴ Yᴴ = cIP X Y := by
  simp only [cIP_sum, Matrix.conjTranspose_apply, star_star]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re, mul_comm]

lemma cIP_I (X Y : CM d) : cIP (Complex.I • X) (Complex.I • Y) = cIP X Y := by
  simp [cIP_sum, Complex.mul_re, Complex.mul_im]

lemma cIP_par (X Y A B : CM d) :
    cIP (X+Y) (A+B) + cIP (X-Y) (A-B) = 2*cIP X A + 2*cIP Y B := by
  simp only [cIP, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, add_mul, mul_add,
    sub_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
  ring

lemma cJ_adj (V X : CM d) : (cJ V X)ᴴ = cJ V Xᴴ := by
  simp [cJ, Matrix.mul_assoc, add_comm]

lemma cJ_add (V X Y : CM d) : cJ V (X+Y) = cJ V X + cJ V Y := by
  simp only [cJ, mul_add, add_mul, smul_add]
  abel

lemma cJ_sub (V X Y : CM d) : cJ V (X-Y) = cJ V X - cJ V Y := by
  simp only [cJ, mul_sub, sub_mul, smul_sub, smul_add]
  abel

lemma cJ_smul (V X : CM d) (z : ℂ) : cJ V (z • X) = z • cJ V X := by
  simp only [cJ, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_comm (1/2:ℂ) z]

lemma cBound (V X : CM d) :
    -(d:ℝ) * cIP X (cJ V X) ≤ cCost V * cR * cIP X X := by
  have h1 := cHermBound V (X+Xᴴ) (by simp [Matrix.IsHermitian, add_comm])
  have h2 := cHermBound V (Complex.I • (X-Xᴴ)) (by
    simp [Matrix.IsHermitian, sub_eq_add_neg, smul_add, add_comm])
  rw [cJ_add, ← cJ_adj] at h1
  rw [cJ_smul, cIP_I, cIP_I, cJ_sub, ← cJ_adj] at h2
  have g := add_le_add h1 h2
  rw [← mul_add, ← mul_add, cIP_par, cIP_par, cIP_adj, cIP_adj] at g
  linarith only [g]

variable {n : ℕ}

noncomputable def cE (a : CI d) : CM d := fun i j => if (i,j) = a then 1 else 0

noncomputable def cAct (H : CM d) (V : Fin n → CM d) (X : CM d) :=
  Complex.I • (X*H-H*X) + ∑ j, cJ (V j) X

noncomputable def cG (H : CM d) (V : Fin n → CM d) : CS d :=
  fun a b => cAct H V (cE b) a.1 a.2

def cGenerator (G : CS d) : Prop :=
  ∃ (H : CM d) (n : ℕ) (V : Fin n → CM d), Hᴴ = H ∧
    ∀ a b : CI d, G a b = cG H V a b

lemma cAct_trace (H : CM d) :
    ∑ a : CI d, (Complex.I • (cE a * H-H*cE a) : CM d) a.1 a.2 = 0 := by
  simp [Fintype.sum_prod_type, cE, Matrix.mul_apply, Finset.sum_sub_distrib,
    mul_ite, ite_mul, ← Finset.mul_sum]

lemma cJ_trace (V : CM d) :
    ∑ a : CI d, cJ V (cE a) a.1 a.2 = - (cCost V : ℂ) := by
  have h (i j : Fin d) : cJ V (cE (i,j)) i j =
      V i i * star (V j j) - (1/2:ℂ)*((Vᴴ*V) i i + (Vᴴ*V) j j) := by
    simp [cJ, cE, Matrix.mul_apply, mul_ite, ite_mul, ite_and, mul_add]
  rw [Fintype.sum_prod_type]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← star_sum]
  change V.trace * star V.trace - 1/2 * ((d:ℂ)*(Vᴴ*V).trace + (d:ℂ)*(Vᴴ*V).trace) = _
  rw [cTrace, cCost, Complex.star_def, Complex.mul_conj]
  push_cast
  ring

lemma cG_trace (H : CM d) (V : Fin n → CM d) :
    (cG H V).trace = ↑(-(∑ j, cCost (V j))) := by
  simp only [Matrix.trace, Matrix.diag_apply, cG, cAct, Matrix.add_apply, Matrix.sum_apply,
    Finset.sum_add_distrib, cAct_trace, zero_add]
  rw [Finset.sum_comm]
  simp only [cJ_trace, Finset.sum_neg_distrib, Complex.ofReal_neg, Complex.ofReal_sum]

noncomputable def cFlat (X : CM d) : CI d → ℂ := fun a => X a.1 a.2

lemma cExpand (X : CM d) : ∑ a : CI d, cFlat X a • cE a = X := by
  ext i j
  simp [Matrix.sum_apply, cE, cFlat, mul_ite]

lemma cAct_apply (H : CM d) (V : Fin n → CM d) (X : CM d) :
    cG H V *ᵥ cFlat X = cFlat (cAct H V X) := by
  have h : cAct H V X = ∑ a : CI d, cFlat X a • cAct H V (cE a) := by
    conv => lhs; rw [← cExpand X]
    simp only [cAct, cJ, Matrix.mul_sum, Matrix.sum_mul, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro a _
    simp only [smul_add, smul_sub, Finset.smul_sum, smul_comm (cFlat X a)]
  rw [h]
  funext a
  simp [Matrix.mulVec, dotProduct, cFlat, Matrix.sum_apply, cG, mul_comm]

lemma cHam (H X : CM d) (hh : Hᴴ = H) :
    cIP X (Complex.I • (X*H-H*X)) = 0 := by
  have h : star (Xᴴ*(X*H-H*X)).trace = (Xᴴ*(X*H-H*X)).trace := by
    rw [← Matrix.trace_conjTranspose, mul_sub, Matrix.conjTranspose_sub, Matrix.trace_sub,
      Matrix.trace_sub]
    simp only [Matrix.conjTranspose_mul, hh, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm H]
    simp only [Matrix.mul_assoc]
  have g := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at g
  simp only [cIP, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.I_mul_re]
  linarith

lemma cAct_bound (H : CM d) (V : Fin n → CM d) (hh : Hᴴ = H) (X : CM d) :
    -(d:ℝ) * cIP X (cAct H V X) ≤ (∑ j, cCost (V j)) * cR * cIP X X := by
  have h : cIP X (cAct H V X) =
      cIP X (Complex.I • (X*H-H*X)) + ∑ j, cIP X (cJ (V j) X) := by
    simp only [cIP, cAct, Matrix.mul_sum, Matrix.trace_sum, mul_add, Matrix.trace_add,
      Complex.add_re, Complex.re_sum]
  rw [h, cHam H X hh, zero_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact sum_le_sum (fun j _ => cBound (V j) X)

-- Differentiate the Leibniz formula at the identity. A nonidentity
-- permutation has at least two off-diagonal factors.
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev CMat (ι : Type) := Matrix ι ι ℂ

noncomputable def cExp (G : CMat ι) : CMat ι :=
  fun a b => ∑' k : ℕ, (G ^ k) a b / (k.factorial : ℂ)

lemma cExp_eq (G : CMat ι) : cExp G = exp G := by
  ext i j
  let e := (Matrix.entryLinearMap ℂ ℂ i j : CMat ι →ₗ[ℂ] ℂ).toContinuousLinearMap
  have h := (expSeries_hasSum_exp (𝕂 := ℂ) G).mapL e
  change (∑' k : ℕ, (G^k) i j / (k.factorial : ℂ)) = e (exp G)
  refine Eq.trans ?_ h.tsum_eq
  apply tsum_congr
  intro k
  rw [expSeries_apply_eq]
  change _ = ((k.factorial : ℂ)⁻¹ • G^k) i j
  simp [div_eq_mul_inv, mul_comm]

omit [DecidableEq ι] in
lemma cEntry {F : ℝ → CMat ι} {A : CMat ι} {t : ℝ} (h : HasDerivAt F A t) (i j : ι) :
    HasDerivAt (fun u => F u i j) (A i j) t := by
  let e := (Matrix.entryLinearMap ℝ ℂ i j : CMat ι →ₗ[ℝ] ℂ).toContinuousLinearMap
  exact e.hasFDerivAt.comp_hasDerivAt _ h

omit [Fintype ι] in
lemma cProdD (s : Finset ι) (f : ι → ℝ → ℂ) (g : ι → ℂ)
    (h : ∀ i, HasDerivAt (f i) (g i) 0) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ i ∈ s, g i * ∏ j ∈ s.erase i, f j 0) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0:ℝ) (1:ℂ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi]
    convert (h i).mul ih using 1
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hn : i ≠ j := by rintro rfl; contradiction
    rw [Finset.erase_insert_of_ne hn, Finset.prod_insert (by simp [hi])]
    ring

lemma cDetD {F : ℝ → CMat ι} {G : CMat ι} (h : HasDerivAt F G 0) (he : F 0 = 1) :
    HasDerivAt (fun t => (F t).det) G.trace 0 := by
  let m (σ : Equiv.Perm ι) (t : ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, F t (σ i) i
  have hd (σ : Equiv.Perm ι) : HasDerivAt (m σ)
      (if σ = 1 then G.trace else 0) 0 := by
    have g := (cProdD univ (fun i t => F t (σ i) i) (fun i => G (σ i) i)
      (fun i => cEntry h (σ i) i)).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    convert g using 1
    rw [he]
    have one (i : ι) : (1 : CMat ι) (σ i) i = if σ i = i then 1 else 0 := Matrix.one_apply
    simp only [one]
    by_cases hs : σ = 1
    · subst σ
      simp [Matrix.trace, Matrix.diag]
    · rw [ite_eq_right hs]
      symm
      suffices e : (∑ i, G (σ i) i * ∏ j ∈ univ.erase i, (if σ j = j then (1:ℂ) else 0)) = 0 by
        rw [e, mul_zero]
      apply sum_eq_zero
      intro i _
      have ex : ∃ j, j ≠ i ∧ σ j ≠ j := by
        by_contra! hfix
        apply hs
        ext k
        by_cases hk : k = i
        · subst k
          by_contra hn
          exact hn (σ.injective (hfix (σ i) hn))
        · exact hfix k hk
      obtain ⟨j,hji,hj⟩ := ex
      rw [Finset.prod_eq_zero (f := fun r => if σ r = r then (1:ℂ) else 0)
        (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩) (ite_eq_right hj), mul_zero]
  simp_rw [Matrix.det_apply']
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
    HasDerivAt.fun_sum (u := univ) (fun σ _ => hd σ)

noncomputable def cFlow (G : CMat ι) (t : ℝ) := exp (t • G)

lemma cFlow_zero (G : CMat ι) : cFlow G 0 = 1 := by simp [cFlow]

lemma cFlowD (G : CMat ι) (t : ℝ) :
    HasDerivAt (cFlow G) (G * cFlow G t) t := hasDerivAt_exp_smul_const' G t

lemma cFlow_detD (G : CMat ι) (t : ℝ) :
    HasDerivAt (fun x => (cFlow G x).det) ((cFlow G t).det * G.trace) t := by
  have h := cFlowD G 0
  rw [cFlow_zero, mul_one] at h
  have hd := cDetD h (cFlow_zero G)
  have he (x : ℝ) : (cFlow G x).det = (cFlow G t).det * (cFlow G (x-t)).det := by
    rw [← Matrix.det_mul]
    unfold cFlow
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl G).smul_left t).smul_right (x-t)),
      ← add_smul, add_sub_cancel]
  conv => arg 1; ext x; rw [he x]
  have hs : HasDerivAt (fun x => (cFlow G x).det) G.trace (t-t) := by simpa using hd
  have hc := hs.scomp t (h := fun x => x - t) ((hasDerivAt_id' t).sub_const t)
  simpa [Function.comp_def] using hc.const_mul (cFlow G t).det

lemma cFlow_det (G : CMat ι) (r : ℝ) (hr : G.trace = (r:ℂ)) (t : ℝ) :
    (cFlow G t).det = ↑(Real.exp (t*r)) := by
  let f (s : ℝ) := (cFlow G s).det * (Real.exp (s * (-r)) : ℂ)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have he := ((hasDerivAt_id' s).mul_const (-r)).exp
    have hg := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s he
    convert (cFlow_detD G s).mul hg using 1
    · rfl
    simp only [hr, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_one, Function.comp_apply]
    ring
  have g := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [f, cFlow_zero, Real.exp_neg, ← div_eq_mul_inv,
    div_eq_one_iff_eq (Complex.exp_ne_zero _)] using g

noncomputable def cNorm (x : ι → ℂ) := ∑ i, Complex.normSq (x i)
noncomputable def cDot (x y : ι → ℂ) := ∑ i, (star (x i) * y i).re

omit [DecidableEq ι] in
lemma cNorm_pos (x : ι → ℂ) : 0 ≤ cNorm x := sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma cFlat_dot (X Y : CM d) : cDot (cFlat X) (cFlat Y) = cIP X Y := by
  rw [cIP_sum, cDot, Fintype.sum_prod_type]
  rfl

lemma cFlat_norm (X : CM d) : cNorm (cFlat X) = cIP X X := by
  rw [cIP_self, cNorm, Fintype.sum_prod_type]
  rfl

lemma cNormD (G : CMat ι) (x : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun u => cNorm (cFlow G u *ᵥ x))
      (2 * cDot (cFlow G t *ᵥ x) (G *ᵥ (cFlow G t *ᵥ x))) t := by
  have hd (i : ι) : HasDerivAt (fun u => (cFlow G u *ᵥ x) i)
      ((G *ᵥ (cFlow G t *ᵥ x)) i) t := by
    rw [Matrix.mulVec_mulVec]
    exact HasDerivAt.fun_sum (u := univ) (fun j _ => (cEntry (cFlowD G t) i j).mul_const (x j))
  simp only [cNorm, cDot, Finset.mul_sum, Complex.normSq_eq_norm_sq]
  apply HasDerivAt.fun_sum
  intro i _
  convert (hd i).norm_sq using 1
  simp [mul_comm]

lemma cVectorBound (H : CM d) (V : Fin n → CM d) (hh : Hᴴ = H) (x : CI d → ℂ) :
    -(d:ℝ) * cDot x (cG H V *ᵥ x) ≤ (∑ j, cCost (V j)) * cR * cNorm x := by
  let X : CM d := fun i j => x (i,j)
  have hx : x = cFlat X := rfl
  rw [hx, cAct_apply, cFlat_dot, cFlat_norm]
  exact cAct_bound _ _ hh _

lemma cCost_one (V : CM 1) : cCost V = 0 := by
  simp [cCost, cIP_self, Matrix.trace]

lemma cFlow_bound (G : CMat ι) (a : ℝ)
    (ha : ∀ x, -cDot x (G *ᵥ x) ≤ a * cNorm x) (x : ι → ℂ) :
    Real.exp (-2*a) * cNorm x ≤ cNorm (exp G *ᵥ x) := by
  let f (t : ℝ) := Real.exp (t * (2*a)) * cNorm (cFlow G t *ᵥ x)
  have h (t : ℝ) : ∃ r, HasDerivAt f r t ∧ 0 ≤ r := by
    refine ⟨_, (((hasDerivAt_id' t).mul_const (2*a)).exp).mul (cNormD G x t), ?_⟩
    have he := mul_le_mul_of_nonneg_left (ha (cFlow G t *ᵥ x))
      (Real.exp_pos (t*(2*a))).le
    linarith only [he]
  have hm : Monotone f := monotone_of_deriv_nonneg (fun t => (h t).choose_spec.1.differentiableAt)
    (fun t => by rw [(h t).choose_spec.1.deriv]; exact (h t).choose_spec.2)
  have he := hm (show (0:ℝ) ≤ 1 by norm_num)
  simp only [f, zero_mul, Real.exp_zero, cFlow_zero, Matrix.one_mulVec, one_mul] at he
  simp only [cFlow, one_smul] at he
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact he

def cDiv (T : CS d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : List (CS d), (∀ G ∈ L, cGenerator G) ∧
    ∀ a b, ‖T a b - (L.map cExp).prod a b‖ < ε

noncomputable def cMin (T : CS d) : ℝ :=
  Real.sqrt (sInf {q : ℝ | ∃ x : CI d → ℂ, cNorm x = 1 ∧ q = cNorm (T *ᵥ x)})

def cAdmissible (d : ℕ) (p : ℝ) : Prop :=
  ∀ T : CS d, cDiv T → 0 ≤ T.det.re ∧ T.det.re ≤ cMin T ^ p

lemma cRate (hd : 0 < d) {p : ℝ} (hp : 0 < p)
    (h : d = 1 ∨ p ≤ 2*d/(1+Real.sqrt 2))
    (H : CM d) (V : Fin n → CM d) (hh : Hᴴ = H) (x : CI d → ℂ) :
    -cDot x (cG H V *ᵥ x) ≤ ((∑ j, cCost (V j)) / p) * cNorm x := by
  have g := cVectorBound H V hh x
  have hr : (∑ j, cCost (V j)) * cR ≤ (d:ℝ) * ((∑ j, cCost (V j))/p) := by
    rcases h with rfl | h
    · simp [cCost_one]
    have hl : cR ≤ (d:ℝ)/p := by
      rw [le_div_iff₀ hp, cR]
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    rw [show (d:ℝ) * ((∑ j, cCost (V j))/p) = (∑ j, cCost (V j)) * (d/p) by ring]
    exact mul_le_mul_of_nonneg_left hl (sum_nonneg fun _ _ => cCost_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  linarith only [g, mul_le_mul_of_nonneg_right hr (cNorm_pos x)]

lemma cProduct (hd : 0 < d) {p : ℝ} (hp : 0 < p)
    (h : d = 1 ∨ p ≤ 2*d/(1+Real.sqrt 2))
    (L : List (CS d)) (hl : ∀ G ∈ L, cGenerator G) :
    ∃ r : ℝ, (L.map cExp).prod.det = (Real.exp (-r) : ℂ) ∧
      ∀ x, Real.exp (-2*(r/p)) * cNorm x ≤ cNorm ((L.map cExp).prod *ᵥ x) := by
  induction L with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons G L ih =>
    obtain ⟨r,hr,hb⟩ := ih (fun A ha => hl A (List.mem_cons_of_mem _ ha))
    obtain ⟨H,n,V,hh,hg⟩ := hl G List.mem_cons_self
    have he : G = cG H V := Matrix.ext hg
    subst G
    let s := ∑ j, cCost (V j)
    have hg' : (exp (cG H V)).det = (Real.exp (-s) : ℂ) := by
      simpa only [cFlow, one_smul, one_mul] using cFlow_det (cG H V) (-s) (cG_trace _ _) 1
    refine ⟨s+r, ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, Matrix.det_mul, hr, cExp_eq, hg',
        neg_add, Real.exp_add, Complex.ofReal_mul]
    · intro x
      simp only [List.map_cons, List.prod_cons, cExp_eq, ← Matrix.mulVec_mulVec,
        add_div, mul_add, Real.exp_add, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hb x) (Real.exp_pos _).le).trans
        (cFlow_bound _ _ (cRate hd hp h H V hh) _)

lemma cProductD (hd : 0 < d) {p : ℝ} (hp : 0 < p)
    (h : d = 1 ∨ p ≤ 2*d/(1+Real.sqrt 2))
    (L : List (CS d)) (hl : ∀ G ∈ L, cGenerator G) (x : CI d → ℂ) :
    let T := (L.map cExp).prod
    0 ≤ T.det.re ∧ T.det.re ^ (2/p) * cNorm x ≤ cNorm (T *ᵥ x) := by
  obtain ⟨r,hr,hb⟩ := cProduct hd hp h L hl
  dsimp only
  rw [hr, Complex.ofReal_re, ← Real.exp_mul, show -r*(2/p) = -2*(r/p) by ring]
  exact ⟨(Real.exp_pos _).le,hb x⟩

lemma cClosure (T : CS d) (ht : cDiv T) (S : Set (CS d)) (hs : IsClosed S)
    (hl : ∀ L : List (CS d), (∀ G ∈ L, cGenerator G) → (L.map cExp).prod ∈ S) :
    T ∈ S := by
  let f : (CI d → CI d → ℂ) → CS d := Matrix.of
  have hf : Continuous f := by unfold f; fun_prop
  change (fun i j => T i j) ∈ f ⁻¹' S
  apply (hs.preimage hf).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨L,hg,h⟩ := ht (ε/2) (half_pos he)
  refine ⟨fun i j => (L.map cExp).prod i j, hl L hg, ?_⟩
  rw [dist_pi_lt_iff he]
  intro i
  rw [dist_pi_lt_iff he]
  intro j
  rw [dist_eq_norm]
  exact (h i j).trans (half_lt_self he)

lemma cClosedBound (hd : 0 < d) {p : ℝ} (hp : 0 < p)
    (h : d = 1 ∨ p ≤ 2*d/(1+Real.sqrt 2)) (T : CS d) (ht : cDiv T) (x : CI d → ℂ) :
    0 ≤ T.det.re ∧ T.det.re ^ (2/p) * cNorm x ≤ cNorm (T *ᵥ x) := by
  have hd' : Continuous (fun A : CS d => A.det.re) := Complex.continuous_re.comp
    (continuous_id.matrix_det)
  have hn : Continuous (fun A : CS d => cNorm (A *ᵥ x)) := by
    unfold cNorm Matrix.mulVec dotProduct
    fun_prop
  exact cClosure T ht {A | 0 ≤ A.det.re ∧ A.det.re ^ (2/p) * cNorm x ≤ cNorm (A *ᵥ x)}
    ((isClosed_le continuous_const hd').inter
      (isClosed_le ((hd'.rpow_const (fun _ => Or.inr (by positivity : 0 ≤ 2/p))).mul
        continuous_const) hn)) (fun L hl => cProductD hd hp h L hl x)

lemma cSuffices (hd : 0 < d) {p : ℝ} (hp : 0 < p)
    (h : d = 1 ∨ p ≤ 2*d/(1+Real.sqrt 2)) : cAdmissible d p := by
  intro T ht
  have hn := (cClosedBound hd hp h T ht 0).1
  refine ⟨hn, ?_⟩
  let i : Fin d := ⟨0,hd⟩
  let x₀ : CI d → ℂ := fun a => if a = (i,i) then 1 else 0
  have hx₀ : cNorm x₀ = 1 := by simp [cNorm, x₀, apply_ite Complex.normSq]
  have he : T.det.re ^ (2/p) ≤ sInf {q : ℝ | ∃ x : CI d → ℂ,
      cNorm x = 1 ∧ q = cNorm (T *ᵥ x)} := by
    refine le_csInf ⟨_,x₀,hx₀,rfl⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    simpa [hx] using (cClosedBound hd hp h T ht x).2
  have hl : T.det.re ^ p⁻¹ ≤ cMin T := by
    rw [show (2:ℝ)/p = p⁻¹ * 2 by ring, Real.rpow_mul hn, Real.rpow_two] at he
    exact Real.le_sqrt_of_sq_le he
  simpa only [Real.rpow_inv_rpow hn hp.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg hn _) hl hp.le

lemma cMin_le (T : CS d) (x : CI d → ℂ) (hx : cNorm x = 1) :
    cMin T ^ (2:ℕ) ≤ cNorm (T *ᵥ x) := by
  let S : Set ℝ := {q : ℝ | ∃ y : CI d → ℂ, cNorm y = 1 ∧ q = cNorm (T *ᵥ y)}
  have he : cNorm (T *ᵥ x) ∈ S := ⟨x,hx,rfl⟩
  have hb : ∀ q ∈ S, 0 ≤ q := by rintro _ ⟨y,_,rfl⟩; exact cNorm_pos _
  unfold cMin
  rw [Real.sq_sqrt (le_csInf (show S.Nonempty from ⟨_,he⟩) hb)]
  exact csInf_le ⟨0,hb⟩ he

lemma cTest {p : ℝ} (hp : 0 < p) (h : cAdmissible d p) (T : CS d) (ht : cDiv T)
    (x : CI d → ℂ) (hx : cNorm x = 1) : T.det.re ^ (2/p) ≤ cNorm (T *ᵥ x) := by
  obtain ⟨hn,he⟩ := h T ht
  refine (Real.rpow_le_rpow hn he (by positivity : 0 ≤ 2/p)).trans ?_
  rw [← Real.rpow_mul (show 0 ≤ cMin T from Real.sqrt_nonneg _), mul_div_cancel₀ _ hp.ne',
    Real.rpow_two]
  exact cMin_le T x hx

-- A single matrix-unit jump attains the extremal infinitesimal decay.
noncomputable def cJump (W : CM d) := cG 0 (fun _ : Fin 1 => W)

lemma cJump_apply (W X : CM d) :
    cJump W *ᵥ cFlat X = cFlat (cJ W X) := by
  rw [cJump, cAct_apply]
  simp [cAct]

lemma cScaled (W X : CM d) {t : ℝ} (ht : 0 ≤ t) :
    cJ ((Real.sqrt t : ℂ) • W) X = t • cJ W X := by
  let z : ℂ := Real.sqrt t
  have hz : z * z = (t:ℂ) := by
    unfold z
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
  have hs : star z = z := Complex.conj_ofReal _
  change cJ (z • W) X = _
  unfold cJ
  rw [Matrix.conjTranspose_smul, hs]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hz]
  rw [← smul_add, smul_comm (1/2:ℂ), ← smul_sub]
  exact Complex.coe_smul _ _

lemma cJump_div (W : CM d) {t : ℝ} (ht : 0 ≤ t) : cDiv (cFlow (cJump W) t) := by
  intro ε he
  refine ⟨[t • cJump W], ?_, ?_⟩
  · intro G hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨0,1,fun _ => (Real.sqrt t : ℂ) • W, by simp, ?_⟩
    intro a b
    simp only [cJump, cG, cAct, cScaled W _ ht]
    simp [cG, cAct]
  · intro a b
    simpa [cExp_eq, cFlow] using he

lemma cJump_trace (i j : Fin d) (h : i ≠ j) :
    (cJump (cE (i,j))).trace = ↑(-(d:ℝ)) := by
  rw [cJump, cG_trace]
  have hs : cIP (cE (i,j)) (cE (i,j)) = 1 := by
    rw [cIP_self]
    simp [cE, apply_ite Complex.normSq, ite_and]
  have ht : (cE (i,j)).trace = 0 := by
    simp [Matrix.trace, cE, ite_and, h]
  simp [cCost, hs, ht]

lemma cJump_dot (i j : Fin d) (x : Fin d → ℝ) :
    cDot (cFlat (cDiag x)) (cJump (cE (i,j)) *ᵥ cFlat (cDiag x)) = x i*x j - x j^2 := by
  rw [cJump_apply, cFlat_dot, cDiag_J]
  simp [cE, apply_ite Complex.normSq, ite_and, ite_mul]

lemma cTestVec (i j : Fin d) (h : i ≠ j) :
    ∃ x : CI d → ℂ, cNorm x = 1 ∧ cDot x (cJump (cE (i,j)) *ᵥ x) = -cR := by
  let a := 1 - Real.sqrt 2
  let b := 1 / Real.sqrt (a^2+1)
  let x : Fin d → ℝ := fun k => if k = i then a*b else if k = j then b else 0
  have ht : (a*b)^2 + b^2 = 1 := by
    unfold b
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨cFlat (cDiag x), ?_, ?_⟩
  · rw [cFlat_norm, cDiag_self]
    have g (k : Fin d) : x k ^ 2 =
        (if k = i then (a*b)^2 else 0) + (if k = j then b^2 else 0) := by
      by_cases e : k = i
      · subst k; simp [x,h]
      · by_cases e' : k = j <;> simp [x,e,e',Ne.symm h]
    simp only [g, Finset.sum_add_distrib]
    simpa using ht
  · rw [cJump_dot]
    simp only [x, ite_true, ite_eq_right (Ne.symm h)]
    have he : a - 1 = -cR * (a^2 + 1) := by
      unfold a cR
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      linear_combination (Real.sqrt 2/2 - 1/2) * hs
    linear_combination b^2 * he - cR * ht

lemma cNecessary (hd : 1 < d) {p : ℝ} (hp : 0 < p) (ha : cAdmissible d p) :
    p ≤ 2*d/(1+Real.sqrt 2) := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,hd⟩
  have hij : i ≠ j := by simp [i,j]
  let W := cE (i,j)
  let G := cJump W
  obtain ⟨x,hx,hv⟩ := cTestVec i j hij
  change cDot x (G *ᵥ x) = -cR at hv
  let u := -(d:ℝ)*(2/p)
  let f (t : ℝ) := cNorm (cFlow G t *ᵥ x) - Real.exp (t*u)
  have hf : HasDerivAt f (2*(-cR)-u) 0 := by
    have h := (cNormD G x 0).sub (((hasDerivAt_id' (0:ℝ)).mul_const u).exp)
    simp only [cFlow_zero, Matrix.one_mulVec, hv, zero_mul, Real.exp_zero, one_mul] at h
    exact h
  have h0 : f 0 = 0 := by simp [f,cFlow_zero,hx]
  have hl : 0 ≤ 2*(-cR)-u := by
    apply ge_of_tendsto hf.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [zero_add, h0, sub_zero, smul_eq_mul]
    apply mul_nonneg (inv_nonneg.mpr ht'.le)
    apply sub_nonneg.mpr
    have g := cTest hp ha (cFlow G t) (cJump_div W ht'.le) x hx
    rw [cFlow_det G (-(d:ℝ)) (cJump_trace i j hij), Complex.ofReal_re, ← Real.exp_mul,
      mul_assoc] at g
    exact g
  rw [le_div_iff₀ (by positivity)]
  unfold u cR at hl
  field_simp at hl
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  dsimp only
  intro p hp
  change cAdmissible d p ↔ _
  constructor
  · intro ha
    rcases (show d = 1 ∨ 1 < d by omega) with r|r
    · exact Or.inl r
    · exact Or.inr (cNecessary r hp ha)
  · exact cSuffices hd hp
