import Target

/-!
# The negative eccentricity gap for connected C-graphs

Formalization of the C-graph interval question in Manna, Mandal, and Tura,
arXiv:2611.06981v1, Open Problem 14.3. The maximum-rule matrix decomposition
comes from their Theorem 7.1. The adjacency gap for even block counts occurs
in Mandal and Mehatari, arXiv:2212.07319v3, Theorem 3.1. Aguilar, Lee, Piato,
and Schweitzer, arXiv:1807.07591v2, established the antiregular spectral
limit. The proof below uses a rank-one update for arbitrary block counts
and obtains the left witness from a trial vector and the spectral theorem.
-/

open scoped ENat

open scoped BigOperators

namespace CGraphResolvent

/-- An invertible linear operator, together with the sum of the coordinates
of its solution for the right hand side 1. -/
def HasMoment {V : Type*} [Fintype V] (L : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (r : ℝ) : Prop :=
  Function.Injective L ∧ ∃ v, L v = 1 ∧ (∑ i, v i) = r

noncomputable def total {V : Type*} [Fintype V] : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum,smul_eq_mul]

noncomputable def allOnes {V : Type*} [Fintype V] : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (LinearMap.id.smulRight (1 : V → ℝ)).comp total

private theorem allOnes_apply {V : Type*} [Fintype V] (v : V → ℝ) :
    allOnes v = (∑ i, v i) • (1 : V → ℝ) := rfl

theorem HasMoment.rankOne {V : Type*} [Fintype V]
    {L : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ} (h : HasMoment L r) (hr : r ≠ 1) :
    HasMoment (allOnes - L) (r / (r-1)) := by
  obtain ⟨hL,v,hLv,hv⟩ := h
  have hz : ∀ w : V → ℝ, ((allOnes - L) : (V → ℝ) →ₗ[ℝ] (V → ℝ)) w = 0 → w = 0 := by
    intro w hw
    let s : ℝ := ∑ i, w i
    have he : allOnes w = L w := sub_eq_zero.mp hw
    have hwv : w = s • v := by
      apply hL
      rw [map_smul,hLv,← he,allOnes_apply]
    have hs : s = s * r := by
      calc
        s = ∑ i, w i := rfl
        _ = ∑ i, (s • v) i := by rw [← hwv]
        _ = s * r := by simp [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hv]
    have hs0 : s = 0 := by
      have hd : s * (r-1) = 0 := by linarith
      exact (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hr)
    simp [hwv,hs0]
  have hbase : ((allOnes-L) : (V → ℝ) →ₗ[ℝ] (V → ℝ)) v = (r-1) • (1 : V → ℝ) := by
    ext i
    simp [allOnes_apply,hLv,hv]
  refine ⟨(LinearMap.ker_eq_bot.mp ?_), (r-1)⁻¹ • v, ?_, ?_⟩
  · rw [LinearMap.ker_eq_bot']
    exact hz
  · rw [map_smul,hbase,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hr),one_smul]
  · simp [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hv,div_eq_inv_mul]

end CGraphResolvent

namespace CGraphResolvent

noncomputable def block {V W : Type*}
    (L : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (K : (W → ℝ) →ₗ[ℝ] (W → ℝ)) :
    (V ⊕ W → ℝ) →ₗ[ℝ] (V ⊕ W → ℝ) :=
  let E := LinearEquiv.sumArrowLequivProdArrow V W ℝ ℝ
  E.symm.toLinearMap.comp ((L.prodMap K).comp E.toLinearMap)

theorem HasMoment.block {V W : Type*} [Fintype V] [Fintype W]
    {L : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {K : (W → ℝ) →ₗ[ℝ] (W → ℝ)} {r s : ℝ}
    (hL : HasMoment L r) (hK : HasMoment K s) :
    HasMoment (CGraphResolvent.block L K) (r+s) := by
  obtain ⟨hLi,v,hLv,hv⟩ := hL
  obtain ⟨hKi,w,hKw,hw⟩ := hK
  let E := LinearEquiv.sumArrowLequivProdArrow V W ℝ ℝ
  have hB : Function.Injective (CGraphResolvent.block L K) := by
    intro a b hab
    change E.symm (L (E a).1,K (E a).2) = E.symm (L (E b).1,K (E b).2) at hab
    have hpair := Prod.mk.inj (E.symm.injective hab)
    exact E.injective (Prod.ext (hLi hpair.1) (hKi hpair.2))
  refine ⟨hB,Sum.elim v w,?_,?_⟩
  · have hE : E (Sum.elim v w) = (v,w) := rfl
    change E.symm (L (E (Sum.elim v w)).1,K (E (Sum.elim v w)).2) = 1
    rw [hE]
    change E.symm (L v,K w) = 1
    rw [hLv,hKw]
    ext i
    cases i <;> rfl
  · simp [Fintype.sum_sum_type,hv,hw]

theorem allOnes_add_smul_moment (a : ℕ) (z : ℝ)
    (hz : z ≠ 0) (haz : (a : ℝ) + z ≠ 0) :
    HasMoment ((allOnes : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ)) + z • LinearMap.id)
      (a / (a+z)) := by
  let L := (allOnes : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ)) + z • LinearMap.id
  have hL (v : Fin a → ℝ) (i : Fin a) : L v i = (∑ j, v j) + z * v i := by
    simp [L,allOnes_apply]
  have hsum (v : Fin a → ℝ) : (∑ i, L v i) = (a+z)*(∑ i, v i) := by
    simp [hL,Finset.sum_add_distrib,← Finset.mul_sum,add_mul]
  have hinj : Function.Injective L := by
    intro v w h
    have hh := congrArg (fun v : Fin a → ℝ => ∑ i, v i) h
    have hh' : (∑ i, v i) = ∑ i, w i :=
      mul_left_cancel₀ haz ((hsum v).symm.trans (hh.trans (hsum w)))
    funext i
    have hi := congrFun h i
    rw [hL,hL,hh'] at hi
    exact mul_left_cancel₀ hz (add_left_cancel hi)
  refine ⟨hinj,fun _ => (a+z)⁻¹,?_,?_⟩
  · ext i
    rw [hL]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Pi.one_apply]
    rw [← add_mul, mul_inv_cancel₀ haz]
  · simp [nsmul_eq_mul,div_eq_mul_inv]

end CGraphResolvent

namespace CGraphResolventBounds

private noncomputable def step (r a z : ℝ) : ℝ := r + a/(a+z)
private noncomputable def newMoment (s : ℝ) : ℝ := s/(s-1)

/-- Numerical bounds for the two shifted adjacency matrices.
The parameters z and −1−z exchange under addition of a block. -/
theorem scalar_bounds (t : ℝ) (ht : 0 < t)
    (htop : t ≤ (Real.sqrt 2 - 1)/2) :
    let u := Real.sqrt 2
    let β := 2-u
    let γ := 2+u
    (∀ r a : ℝ, β ≤ r → 1 ≤ a →
      let s := step r a t
      1 < s ∧ 1 < newMoment s ∧ newMoment s ≤ γ) ∧
    (∀ r a : ℝ, 1 < r → r ≤ γ → (a = 1 ∨ 2 ≤ a) →
      let s := step r a (-1-t)
      s ≠ 1 ∧ β ≤ newMoment s) ∧
    (∀ a b : ℝ, 1 ≤ a → (b = 1 ∨ 2 ≤ b) →
      β ≤ a/(1+t) ∧
      let s := step (-(a/t)) b (-1-t)
      s ≠ 1 ∧ β ≤ newMoment s) := by
  let u := Real.sqrt 2
  let β := 2-u
  let γ := 2+u
  change (∀ r a : ℝ, β ≤ r → 1 ≤ a → _) ∧ _ ∧ _
  have hu : u^2 = 2 := Real.sq_sqrt (by norm_num)
  have hup : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : 1 < u := by nlinarith
  have hu2 : u < 2 := by nlinarith
  have hut : (1+t)*(2*u-2) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right htop (show 0 ≤ 2*u-2 by linarith)
    nlinarith
  have htinv : 2+2*u ≤ 1/t := by
    apply (le_div_iff₀ ht).2
    have h := mul_le_mul_of_nonneg_left htop (show 0 ≤ 2+2*u by linarith)
    nlinarith
  have hfrac (a : ℝ) (ha : 1 ≤ a) : 2*u-2 ≤ a/(a+t) := by
    apply (le_div_iff₀ (by linarith : 0 < a+t)).2
    have h := mul_nonneg (show 0 ≤ 3-2*u by nlinarith) (sub_nonneg.mpr ha)
    nlinarith
  have hnegative (s : ℝ) (hs : s ≤ -u) : s ≠ 1 ∧ β ≤ newMoment s := by
    refine ⟨by linarith,?_⟩
    unfold newMoment
    apply (le_div_iff_of_neg (show s-1 < 0 by linarith)).2
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u-1 by linarith)
      (show s+u ≤ 0 by linarith)
    dsimp [β]
    nlinarith
  have hpositive (s : ℝ) (hs : 1 < s) : 1 < newMoment s := by
    unfold newMoment
    apply (lt_div_iff₀ (by linarith : 0 < s-1)).2
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro r a hr ha
    dsimp only
    have hs : u ≤ step r a t := by
      unfold step
      have h := hfrac a ha
      dsimp [β] at hr
      linarith
    have hsp : 1 < step r a t := hu1.trans_le hs
    refine ⟨hsp,hpositive _ hsp,?_⟩
    unfold newMoment
    apply (div_le_iff₀ (by linarith : 0 < step r a t-1)).2
    have h := mul_nonneg (show 0 ≤ 1+u by linarith) (sub_nonneg.mpr hs)
    nlinarith
  · intro r a hr hrg ha
    rcases ha with rfl | ha
    · apply hnegative
      have he : step r 1 (-1-t) = r - 1/t := by
        unfold step
        rw [show (1:ℝ)+(-1-t) = -t by ring, div_neg]
        ring
      rw [he]
      linarith
    · have hs : 1 < step r a (-1-t) := by
        unfold step
        have hd : 0 < a+(-1-t) := by linarith
        have hp : 0 < a/(a+(-1-t)) := div_pos (by linarith) hd
        linarith
      exact ⟨ne_of_gt hs, (show β < 1 by dsimp [β]; linarith).le.trans (hpositive _ hs).le⟩
  · intro a b ha hb
    have hbase : β ≤ a/(1+t) := by
      have h := hfrac a ha
      have h' : 2*u-2 ≤ a/(1+t) := by
        apply (le_div_iff₀ (by linarith : 0 < 1+t)).2
        linarith
      dsimp [β]
      nlinarith
    refine ⟨hbase, hnegative _ ?_⟩
    have ha' : 1/t ≤ a/t := div_le_div_of_nonneg_right ha ht.le
    rcases hb with rfl | hb
    · have he : step (-(a/t)) 1 (-1-t) = -(a/t) - 1/t := by
        unfold step
        rw [show (1:ℝ)+(-1-t) = -t by ring, div_neg]
        ring
      rw [he]
      linarith
    · unfold step
      have hd : 0 < b+(-1-t) := by linarith
      have hlim : b/(b+(-1-t)) ≤ 3 := by
        apply (div_le_iff₀ hd).2
        nlinarith
      linarith

end CGraphResolventBounds

open scoped Classical

namespace CGraphResolvent

noncomputable def shift {V : Type*} [Fintype V] (G : SimpleGraph V) (z : ℝ) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) := by
  classical
  exact (G.adjMatrix ℝ).mulVecLin - z • LinearMap.id

private theorem shift_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (z : ℝ)
    (v : V → ℝ) (i : V) :
    shift G z v i = (∑ j, (if G.Adj i j then 1 else 0) * v j) - z * v i := by
  classical
  simp [shift,Matrix.mulVec_apply_eq_sum,SimpleGraph.adjMatrix_apply]

private theorem indicator_compl {V : Type*} (G : SimpleGraph V) (i j : V) :
    (if Gᶜ.Adj i j then (1 : ℝ) else 0) =
      1 - (if G.Adj i j then 1 else 0) - (if i = j then 1 else 0) := by
  classical
  simp only [SimpleGraph.compl_adj]
  by_cases he : i = j
  · subst j
    simp
  · by_cases ha : G.Adj i j <;> simp [he,ha]

private theorem shift_step {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℕ) (z : ℝ) :
    shift (G.sum (⊤ : SimpleGraph (Fin a)))ᶜ z =
      (allOnes : (V ⊕ Fin a → ℝ) →ₗ[ℝ] (V ⊕ Fin a → ℝ)) -
        block (shift G (-1-z)) (allOnes + z • LinearMap.id) := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  change shift (G.sum (⊤ : SimpleGraph (Fin a)))ᶜ z v i =
    allOnes v i - CGraphResolvent.block (shift G (-1-z)) (allOnes + z • LinearMap.id) v i
  rw [shift_apply,allOnes_apply]
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  cases i with
  | inl i =>
    change _ = (∑ j, v j) - shift G (-1-z) (v ∘ Sum.inl) i
    rw [shift_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [Function.comp_apply]
    let P (j : V) := ((G.sum (⊤ : SimpleGraph (Fin a)))ᶜ).Adj (Sum.inl i) (Sum.inl j)
    have hleft (j : V) : @ite ℝ (P j) (Classical.propDecidable _) 1 0 =
        1 - (if G.Adj i j then 1 else 0) - (if i = j then 1 else 0) := by
      by_cases he : i = j
      · subst j
        simp [P, SimpleGraph.compl_adj]
      · by_cases ha : G.Adj i j <;> simp [P, SimpleGraph.compl_adj, he,ha]
    have hright (j : Fin a) : ((G.sum (⊤ : SimpleGraph (Fin a)))ᶜ).Adj (Sum.inl i) (Sum.inr j) := by
      simp [SimpleGraph.compl_adj]
    dsimp only [P] at hleft
    simp only [hleft,hright,ite_true,one_mul,sub_mul,Finset.sum_sub_distrib]
    have he : (∑ j : V, (if i = j then 1 else 0) * v (Sum.inl j)) = v (Sum.inl i) := by
      simp [ite_mul]
    rw [he]
    ring
  | inr i =>
    have hr : CGraphResolvent.block (shift G (-1-z)) (allOnes + z • LinearMap.id)
        v (Sum.inr i) = (∑ j : Fin a, v (Sum.inr j)) + z * v (Sum.inr i) := by
      change (allOnes : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ)) (v ∘ Sum.inr) i +
        z * v (Sum.inr i) = _
      simp [allOnes_apply]
    rw [hr]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    have hleft (j : V) : ((G.sum (⊤ : SimpleGraph (Fin a)))ᶜ).Adj (Sum.inr i) (Sum.inl j) := by
      simp [SimpleGraph.compl_adj]
    have hright (j : Fin a) : ¬ ((G.sum (⊤ : SimpleGraph (Fin a)))ᶜ).Adj (Sum.inr i) (Sum.inr j) := by
      simp [SimpleGraph.compl_adj]
    simp only [hleft,hright,ite_true,ite_false,one_mul,zero_mul,Finset.sum_const_zero,add_zero]
    ring

theorem shift_step_moment {V : Type*} [Fintype V] (G : SimpleGraph V) (a : ℕ) (z r : ℝ)
    (hG : HasMoment (shift G (-1-z)) r)
    (hz : z ≠ 0) (haz : (a : ℝ)+z ≠ 0) (hs : r+a/(a+z) ≠ 1) :
    HasMoment (shift (G.sum (⊤ : SimpleGraph (Fin a)))ᶜ z)
      ((r+a/(a+z))/(r+a/(a+z)-1)) := by
  rw [shift_step]
  exact (hG.block (allOnes_add_smul_moment a z hz haz)).rankOne hs

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

private theorem edgeless_moment {V : Type*} [Fintype V] (z : ℝ) (hz : z ≠ 0) :
    HasMoment (shift (⊥ : SimpleGraph V) z) ((Fintype.card V : ℝ)/(-z)) := by
  classical
  have he : shift (⊥ : SimpleGraph V) z = (-z) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext i
    simp [shift_apply, neg_mul]
  rw [he]
  have hneg : -z ≠ 0 := neg_ne_zero.mpr hz
  refine ⟨?_,fun _ => (-z)⁻¹,?_,?_⟩
  · intro a b hab
    funext i
    have hi : (-z) * a i = (-z) * b i := congrFun hab i
    exact mul_left_cancel₀ hneg hi
  · ext i
    change (-z) * (-z)⁻¹ = 1
    exact mul_inv_cancel₀ hneg
  · simp [nsmul_eq_mul,div_eq_mul_inv]

private theorem singleton_graph (a : ℕ) : fromReverse [a] = (⊥ : SimpleGraph (Vertices [a])) := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  change PEmpty ⊕ Fin a at i j
  cases i with
  | inl i => exact i.elim
  | inr i =>
    cases j with
    | inl j => exact j.elim
    | inr j =>
      change ((⊥ : SimpleGraph PEmpty).sum (⊤ : SimpleGraph (Fin a)))ᶜ.Adj
        (.inr i) (.inr j) ↔ False
      simp [SimpleGraph.compl_adj]

theorem nonempty_shifted_moments (t : ℝ) (ht : 0 < t)
    (htop : t ≤ (Real.sqrt 2 - 1)/2) (xs : List ℕ)
    (hne : xs ≠ []) (hp : ∀ a ∈ xs, 0 < a) :
    (∃ r, HasMoment (shift (fromReverse xs) (-1-t)) r ∧ 2-Real.sqrt 2 ≤ r) ∧
    (xs.length ≥ 2 → ∃ r, HasMoment (shift (fromReverse xs) t) r ∧
      1 < r ∧ r ≤ 2+Real.sqrt 2) := by
  have hroot2 : Real.sqrt 2 < 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hp := Real.sqrt_nonneg 2
    nlinarith
  have ht1 : t < 1 := by linarith
  obtain ⟨hpos,hneg,hbase⟩ := CGraphResolventBounds.scalar_bounds t ht htop
  have htn : -1-t ≠ 0 := by linarith
  induction xs with
  | nil => exact (hne rfl).elim
  | cons b rest ih =>
    have hb : 1 ≤ b := hp b (by simp)
    have hbr : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hba : (b:ℝ)+t ≠ 0 := by linarith
    have hb_cases : (b:ℝ) = 1 ∨ 2 ≤ (b:ℝ) := by
      have he : b = 1 ∨ 2 ≤ b := by omega
      rcases he with he | he
      · left
        simp [he]
      · right
        exact_mod_cast he
    have hban : (b:ℝ)+(-1-t) ≠ 0 := by
      rcases hb_cases with he | he <;> linarith
    cases rest with
    | nil =>
      obtain ⟨hbound,_,_⟩ := hbase (b:ℝ) 1 hbr (Or.inl rfl)
      have hsingle := edgeless_moment (V := Vertices [b]) (-1-t) htn
      have hcard : Fintype.card (Vertices [b]) = b := by
        change Fintype.card (PEmpty ⊕ Fin b) = b
        simp
      refine ⟨⟨(b:ℝ)/(1+t),?_,hbound⟩, by simp⟩
      rw [singleton_graph]
      rw [hcard, show -(-1-t) = 1+t by ring] at hsingle
      exact hsingle
    | cons a rest =>
      have hpa : ∀ x ∈ a::rest, 0 < x := fun x hx => hp x (by simp [hx])
      have hprev := ih (by simp) hpa
      obtain ⟨rn,hrn,hrnBound⟩ := hprev.1
      obtain ⟨hs,hsp,hsb⟩ := hpos rn (b:ℝ) hrnBound hbr
      have hstepP : HasMoment (shift (fromReverse (b::a::rest)) t)
          (CGraphResolventBounds.newMoment (CGraphResolventBounds.step rn b t)) := by
        change HasMoment (shift ((fromReverse (a::rest)).sum (⊤ : SimpleGraph (Fin b)))ᶜ t) _
        exact shift_step_moment _ b t rn hrn ht.ne' hba hs.ne'
      refine ⟨?_, fun _ => ⟨_,hstepP,hsp,hsb⟩⟩
      by_cases hlong : 2 ≤ (a::rest).length
      · obtain ⟨rp,hrp,hlo,hhi⟩ := hprev.2 hlong
        obtain ⟨hne1,hbound⟩ := hneg rp b hlo hhi hb_cases
        refine ⟨_, ?_, hbound⟩
        have he : -1-(-1-t) = t := by ring
        have hprevP : HasMoment (shift (fromReverse (a::rest)) (-1-(-1-t))) rp := by
          rwa [he]
        exact shift_step_moment _ b (-1-t) rp hprevP htn hban hne1
      · have he : rest = [] := by cases rest <;> simp_all
        subst rest
        have ha : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast hpa a (by simp)
        obtain ⟨_,hne1,hbound⟩ := hbase a b ha hb_cases
        refine ⟨_,?_,hbound⟩
        have hc : Fintype.card (Vertices [a]) = a := by
          change Fintype.card (PEmpty ⊕ Fin a) = a
          simp
        have hprevP : HasMoment (shift (fromReverse [a]) (-1-(-1-t))) (-(a/t)) := by
          rw [singleton_graph,show -1-(-1-t) = t by ring]
          simpa [hc,div_neg] using edgeless_moment (V := Vertices [a]) t ht.ne'
        exact shift_step_moment _ b (-1-t) _ hprevP htn hban hne1

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

private theorem sum_shift {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (z : ℝ) :
    shift (G.sum H) z = block (shift G z) (shift H z) := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  cases i with
  | inl i =>
    change shift (G.sum H) z v (Sum.inl i) = shift G z (v ∘ Sum.inl) i
    rw [shift_apply,shift_apply,Fintype.sum_sum_type]
    simp [SimpleGraph.sum_adj]
  | inr i =>
    change shift (G.sum H) z v (Sum.inr i) = shift H z (v ∘ Sum.inr) i
    rw [shift_apply,shift_apply,Fintype.sum_sum_type]
    simp [SimpleGraph.sum_adj]

private theorem complete_shift (a : ℕ) (t : ℝ) :
    shift (⊤ : SimpleGraph (Fin a)) (-1-t) = allOnes + t • LinearMap.id := by
  classical
  apply LinearMap.ext
  intro v
  funext i
  rw [shift_apply]
  change _ = (allOnes : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ)) v i + t * v i
  rw [allOnes_apply]
  simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  have h (j : Fin a) :
      (@ite ℝ ((⊤ : SimpleGraph (Fin a)).Adj i j) (Classical.propDecidable _) 1 0) * v j =
        v j - (if i = j then v j else 0) := by
    by_cases he : i = j <;> simp [he]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

theorem complement_shift_injective (t : ℝ) (ht : 0 < t)
    (htop : t ≤ (Real.sqrt 2 - 1)/2) (a : ℕ) (xs : List ℕ)
    (hne : xs ≠ []) (hp : ∀ b ∈ xs, 0 < b) :
    Function.Injective (shift (fromReverse (a :: xs))ᶜ (-1-t)) := by
  change Function.Injective
    (shift (((fromReverse xs).sum (⊤ : SimpleGraph (Fin a)))ᶜ)ᶜ (-1-t))
  rw [compl_compl, sum_shift, complete_shift]
  obtain ⟨r,hr,_⟩ := (nonempty_shifted_moments t ht htop xs hne hp).1
  have htop := allOnes_add_smul_moment a t ht.ne' (by positivity)
  exact (hr.block htop).1

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

/-- The complete join of two nonempty sides has diameter at most two. -/
theorem edist_compl_sum_le_two {V W : Type} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (u v : V ⊕ W) :
    (G.sum H)ᶜ.edist u v ≤ 2 := by
  classical
  let A := (G.sum H)ᶜ
  have hab (i : V) (j : W) : A.Adj (Sum.inl i) (Sum.inr j) := by
    simp [A,SimpleGraph.compl_adj]
  have helper {i j k : V ⊕ W} (hi : A.Adj i k) (hj : A.Adj k j) : A.edist i j ≤ 2 := by
    simpa using (SimpleGraph.Walk.cons hi (.cons hj .nil)).edist_le
  rcases u with i | i <;> rcases v with j | j
  · exact helper (hab i (Classical.choice inferInstance))
      (hab j (Classical.choice inferInstance)).symm
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hab i j)]
    norm_num
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hab j i).symm]
    norm_num
  · exact helper (hab (Classical.choice inferInstance) i).symm
      (hab (Classical.choice inferInstance) j)

/-- For a pair of distinct vertices with eccentricity at most one, the
maximum-rule entry equals one. The other entries are those of the doubled
complement adjacency. -/
theorem maxMatrix_apply_compl {V : Type} (G : SimpleGraph V)
    (hdiam : ∀ u v, G.edist u v ≤ 2) (u v : V) :
    maxMatrix G u v = (2:ℝ) * (Gᶜ.adjMatrix ℝ) u v +
      if u ≠ v ∧ G.eccent u ≤ 1 ∧ G.eccent v ≤ 1 then 1 else 0 := by
  classical
  change (if (G.dist u v : ℕ∞) = max (G.eccent u) (G.eccent v)
    then (G.dist u v : ℝ) else 0) = _
  by_cases huv : u = v
  · subst v
    simp [SimpleGraph.adjMatrix_apply]
  by_cases ha : G.Adj u v
  · have hd := SimpleGraph.dist_eq_one_iff_adj.mpr ha
    have hmax : 1 ≤ max (G.eccent u) (G.eccent v) :=
      (SimpleGraph.edist_eq_one_iff_adj.mpr ha) ▸
        (G.edist_le_eccent (u := u) (v := v)).trans (le_max_left _ _)
    have he : (1:ℕ∞) = max (G.eccent u) (G.eccent v) ↔
        G.eccent u ≤ 1 ∧ G.eccent v ≤ 1 := by
      constructor
      · intro hh
        exact ⟨(le_max_left _ _).trans_eq hh.symm,(le_max_right _ _).trans_eq hh.symm⟩
      · intro hh
        exact le_antisymm hmax (max_le hh.1 hh.2)
    simp [hd,he,SimpleGraph.adjMatrix_apply,SimpleGraph.compl_adj,huv,ha]
  · have hd : G.edist u v = 2 := by
      apply le_antisymm (hdiam u v)
      have hne : ¬ G.edist u v ≤ 1 := fun h => by
        rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp h with hh | hh
        · exact ha hh
        · exact huv hh
      have hfin : G.edist u v ≠ ⊤ :=
        ne_top_of_le_ne_top (by norm_num) (hdiam u v)
      obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp hfin
      rw [← hd] at hne ⊢
      norm_cast at hne ⊢
      omega
    have hdist : G.dist u v = 2 := by
      change (G.edist u v).toNat = 2
      rw [hd]
      rfl
    have hdom : ¬G.eccent u ≤ 1 :=
      fun hh => ha ((G.eccent_le_one_iff u).mp hh v huv)
    have hem : max (G.eccent u) (G.eccent v) = 2 := by
      apply le_antisymm
      · exact max_le ((G.eccent_le_iff _ _).mpr (hdiam u))
          ((G.eccent_le_iff _ _).mpr (hdiam v))
      · exact hd ▸ (G.edist_le_eccent (u := u) (v := v)).trans (le_max_left _ _)
    simp [hdist,hem,SimpleGraph.adjMatrix_apply,SimpleGraph.compl_adj,huv,ha,hdom]

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

/-- The maximum-rule clique on the dominating vertices contributes no
eigenvalue below −1. On that range the eigenvector also belongs to the
doubled complement adjacency. -/
theorem maxMatrix_mulVec_compl {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdiam : ∀ u v, G.edist u v ≤ 2) (lam : ℝ) (hlam : lam < -1) (v : V → ℝ)
    (hv : (maxMatrix G).mulVec v = lam • v) :
    (Gᶜ.adjMatrix ℝ).mulVec v = (lam/2) • v := by
  classical
  let S := Finset.univ.filter (fun u : V => G.eccent u ≤ 1)
  let s := ∑ u ∈ S, v u
  have hdom (u : V) : u ∈ S ↔ G.eccent u ≤ 1 := by simp [S]
  have hrow (u : V) (hu : u ∈ S) : s - v u = lam * v u := by
    have hu' := (hdom u).mp hu
    have hz (w : V) : (Gᶜ.adjMatrix ℝ) u w = 0 := by
      by_cases he : u = w
      · subst w
        simp [SimpleGraph.adjMatrix_apply]
      · have ha := (G.eccent_le_one_iff u).mp hu' w he
        simp [SimpleGraph.adjMatrix_apply,SimpleGraph.compl_adj,ha]
    have hcoeff (w : V) :
        maxMatrix G u w * v w = (if w ∈ S then v w else 0) - (if u = w then v w else 0) := by
      rw [maxMatrix_apply_compl G hdiam u w,hz w]
      by_cases he : u = w
      · subst w
        simp [hu]
      · by_cases hw : w ∈ S
        · have hw' := (hdom w).mp hw
          simp [he,hu',hw,hw']
        · have hw' : ¬ G.eccent w ≤ 1 := fun hh => hw ((hdom w).mpr hh)
          simp [he,hu',hw,hw']
    have hsum := congrFun hv u
    simp only [Matrix.mulVec_apply_eq_sum,Pi.smul_apply,smul_eq_mul,hcoeff,
      Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hsum
    rw [← Finset.sum_filter] at hsum
    have hre : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
    rwa [hre] at hsum
  have hs : s = 0 := by
    have he (u : V) (hu : u ∈ S) : (lam+1)*v u = s := by
      have hh := hrow u hu
      linarith
    have hsum : (∑ u ∈ S, (lam+1)*v u) = ∑ u ∈ S, s :=
      Finset.sum_congr rfl he
    rw [← Finset.mul_sum, Finset.sum_const,nsmul_eq_mul] at hsum
    change (lam+1)*s = (S.card:ℝ)*s at hsum
    have hne : lam+1-(S.card:ℝ) ≠ 0 := by
      have hcard : (0:ℝ) ≤ S.card := by positivity
      linarith
    have hh : (lam+1-(S.card:ℝ))*s = 0 := by nlinarith
    exact (mul_eq_zero.mp hh).resolve_left hne
  have hzero (u : V) (hu : u ∈ S) : v u = 0 := by
    have hh := hrow u hu
    have hmul : (lam+1)*v u = 0 := by nlinarith
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
  funext u
  have hsum := congrFun hv u
  simp only [Matrix.mulVec_apply_eq_sum,Pi.smul_apply,smul_eq_mul] at hsum ⊢
  have hcoeff (w : V) : maxMatrix G u w * v w =
      2 * ((Gᶜ.adjMatrix ℝ) u w * v w) := by
    rw [maxMatrix_apply_compl G hdiam u w]
    split_ifs with h
    · rw [hzero w ((hdom w).mpr h.2.2)]
      ring
    · ring
  simp only [hcoeff, ← Finset.mul_sum] at hsum
  linarith

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

private theorem positive_vertices_nonempty (a : ℕ) (xs : List ℕ) (ha : 0 < a) :
    Nonempty (Vertices (a :: xs)) :=
  ⟨(Sum.inr ⟨0,ha⟩ : Vertices xs ⊕ Fin a)⟩

private theorem gap_aux (lam : ℝ) (hleft : -1-Real.sqrt 2 ≤ lam) (hright : lam < -2)
    (xs : List ℕ) (hne : xs ≠ []) (hp : ∀ a ∈ xs, 0 < a)
    (hconn : (fromReverse xs).Connected) (v : Vertices xs → ℝ) (hv0 : v ≠ 0)
    (hv : (maxMatrix (fromReverse xs)).mulVec v = lam • v) : False := by
  classical
  match xs with
  | [] => exact (hne rfl).elim
  | [a] =>
    rw [singleton_graph] at hconn hv
    letI : Subsingleton (Vertices [a]) := (SimpleGraph.connected_bot_iff.mp hconn).1
    have hz : maxMatrix (⊥ : SimpleGraph (Vertices [a])) = 0 := by
      ext i j
      have he : i = j := Subsingleton.elim _ _
      subst j
      simp [maxMatrix]
    rw [hz,Matrix.zero_mulVec] at hv
    have hlam : lam ≠ 0 := by linarith
    have hv' : v = 0 := (smul_eq_zero.mp hv.symm).resolve_left hlam
    exact hv0 hv'
  | a::b::rest =>
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    letI : Nonempty (Vertices (b :: rest)) := positive_vertices_nonempty b rest hb
    letI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
    have hd : ∀ u v, (fromReverse (a::b::rest)).edist u v ≤ 2 :=
      edist_compl_sum_le_two (fromReverse (b::rest)) (⊤ : SimpleGraph (Fin a))
    have hEig := maxMatrix_mulVec_compl _ hd lam (by linarith) v hv
    let t := -1-lam/2
    have ht : 0 < t := by dsimp [t]; linarith
    have htop : t ≤ (Real.sqrt 2 - 1)/2 := by dsimp [t]; linarith
    have hinj := complement_shift_injective t ht htop a (b::rest) (by simp)
      (fun c hc => hp c (List.mem_cons_of_mem _ hc))
    have hzero : shift (fromReverse (a::b::rest))ᶜ (-1-t) v = 0 := by
      funext i
      rw [shift_apply]
      have he := congrFun hEig i
      simp [Matrix.mulVec_apply_eq_sum, SimpleGraph.adjMatrix_apply, ite_mul] at he
      simp [show -1-t = lam/2 by dsimp [t]; ring, ite_mul, he]
    exact hv0 (hinj (hzero.trans (map_zero _).symm))

/-- The closed left endpoint and the open band up to −2 are free from
maximum-rule eccentricity eigenvalues of the connected C-graphs. -/
theorem gap_closed_left (lam : ℝ) (hleft : -1-Real.sqrt 2 ≤ lam) (hright : lam < -2) :
    ¬ realized lam := by
  rintro ⟨sizes,⟨hs,hspos,hconn⟩,v,hv0,hv⟩
  exact gap_aux lam hleft hright sizes.reverse (by simpa) (by simpa)
    hconn v hv0 hv

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

/-- Nonzero eigenvalues of the complement produce twice those eigenvalues
in the maximum-rule eccentricity matrix. -/
theorem compl_mulVec_maxMatrix {V : Type} [Fintype V] (G : SimpleGraph V)
    (hdiam : ∀ u v, G.edist u v ≤ 2) (mu : ℝ) (hmu : mu ≠ 0) (v : V → ℝ)
    (hv : (Gᶜ.adjMatrix ℝ).mulVec v = mu • v) :
    (maxMatrix G).mulVec v = (2*mu) • v := by
  classical
  have hzero (u : V) (hu : G.eccent u ≤ 1) : v u = 0 := by
    have hrow (w : V) : (Gᶜ.adjMatrix ℝ) u w = 0 := by
      by_cases h : u = w
      · subst w
        simp [SimpleGraph.adjMatrix_apply]
      · have ha := (G.eccent_le_one_iff u).mp hu w h
        simp [SimpleGraph.adjMatrix_apply,SimpleGraph.compl_adj,ha]
    have h := congrFun hv u
    simp only [Matrix.mulVec_apply_eq_sum,hrow,zero_mul,Finset.sum_const_zero,
      Pi.smul_apply,smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hmu
  funext u
  have h := congrFun hv u
  simp only [Matrix.mulVec_apply_eq_sum,Pi.smul_apply,smul_eq_mul] at h ⊢
  have hcoeff (w : V) : maxMatrix G u w * v w =
      2 * ((Gᶜ.adjMatrix ℝ) u w * v w) := by
    rw [maxMatrix_apply_compl G hdiam u w]
    split_ifs with h
    · rw [hzero w h.2.2]
      ring
    · ring
  simp only [hcoeff, ← Finset.mul_sum]
  rw [h]
  ring

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

private theorem adjMatrix_eq_of_graph_eq {V : Type} (G H : SimpleGraph V)
    [dG : DecidableRel G.Adj] [dH : DecidableRel H.Adj] (h : G = H) :
    G.adjMatrix ℝ = H.adjMatrix ℝ := by
  subst H
  obtain rfl : dH = dG := Subsingleton.elim _ _
  rfl

private theorem realize_from_sum (a b : ℕ) (rest : List ℕ) (ha : 0 < a)
    (hp : ∀ n ∈ b :: rest, 0 < n) (mu : ℝ) (hmu : mu ≠ 0)
    (v : Vertices (b::rest) ⊕ Fin a → ℝ) (hv0 : v ≠ 0)
    (hv : (((fromReverse (b::rest)).sum (⊤ : SimpleGraph (Fin a))).adjMatrix ℝ).mulVec v =
      mu • v) :
    realized (2*mu) := by
  classical
  let sizes := (a :: b :: rest).reverse
  have hrev : sizes.reverse = a :: b :: rest := by simp [sizes]
  have base : ∃ w : Vertices (a::b::rest) → ℝ, w ≠ 0 ∧
      (maxMatrix (fromReverse (a::b::rest))).mulVec w = (2*mu) • w := by
    haveI : Nonempty (Vertices (b::rest)) := positive_vertices_nonempty b rest (hp b (by simp))
    haveI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
    have hd : ∀ u v, (fromReverse (a::b::rest)).edist u v ≤ 2 :=
      edist_compl_sum_le_two (fromReverse (b::rest)) (⊤ : SimpleGraph (Fin a))
    have hcv : ((fromReverse (a::b::rest))ᶜ.adjMatrix ℝ).mulVec v = mu • v := by
      have he : (fromReverse (a::b::rest))ᶜ =
          (fromReverse (b::rest)).sum (⊤ : SimpleGraph (Fin a)) := compl_compl _
      funext i
      have hh := congrFun hv i
      change (∑ j : Vertices (b::rest) ⊕ Fin a,
        (((fromReverse (b::rest)).sum (⊤ : SimpleGraph (Fin a))).adjMatrix ℝ) i j * v j) = _ at hh
      change (∑ j : Vertices (a::b::rest),
        ((fromReverse (a::b::rest))ᶜ.adjMatrix ℝ) i j * v j) = _
      have hterm (j : Vertices (a::b::rest)) :
          ((fromReverse (a::b::rest))ᶜ.adjMatrix ℝ) i j =
            (((fromReverse (b::rest)).sum (⊤ : SimpleGraph (Fin a))).adjMatrix ℝ) i j :=
        congrArg (fun M : Matrix (Vertices (a::b::rest)) (Vertices (a::b::rest)) ℝ => M i j)
          (adjMatrix_eq_of_graph_eq _ _ he)
      refine (Finset.sum_congr ?_ fun j _ => congrArg (fun t : ℝ => t * v j) (hterm j)).trans hh
      exact Finset.eq_univ_of_forall (fun j => Finset.mem_univ j)
    exact ⟨v,hv0,compl_mulVec_maxMatrix _ hd mu hmu v hcv⟩
  refine ⟨sizes,⟨by simp [sizes],?_,?_⟩,?_⟩
  · intro n hn
    have hm : n ∈ a :: b :: rest := List.mem_reverse.mp hn
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ha
    · exact hp n hm
  · unfold graph
    rw [hrev]
    haveI : Nonempty (Vertices (b::rest)) := positive_vertices_nonempty b rest (hp b (by simp))
    haveI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
    have hd : ∀ u v, (fromReverse (a::b::rest)).edist u v ≤ 2 :=
      edist_compl_sum_le_two (fromReverse (b::rest)) (⊤ : SimpleGraph (Fin a))
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inr ⟨0,ha⟩, fun w => SimpleGraph.reachable_of_edist_ne_top ?_⟩
    exact ne_top_of_le_ne_top (by norm_num) (hd _ w)
  · unfold graph
    rwa [hrev]

theorem right_endpoint : realized (-2) := by
  classical
  let v : Vertices [1] ⊕ Fin 2 → ℝ :=
    Sum.elim (fun _ => 0) (fun i => if i = 0 then 1 else -1)
  have hv0 : v ≠ 0 := by
    intro he
    have hh := congrFun he (Sum.inr 0)
    norm_num [v] at hh
  have hv : (((fromReverse [1]).sum (⊤ : SimpleGraph (Fin 2))).adjMatrix ℝ).mulVec v =
      (-1:ℝ) • v := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
    cases i with
    | inl i => simp [v,SimpleGraph.adjMatrix_apply,SimpleGraph.sum_adj]
    | inr i =>
      fin_cases i <;>
        norm_num [v,SimpleGraph.adjMatrix_apply,SimpleGraph.sum_adj,Fin.sum_univ_two]
  simpa using realize_from_sum 2 1 [] (by norm_num) (by simp) (-1) (by norm_num) v hv0 hv

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

def singletonSizes : ℕ → List ℕ
  | 0 => []
  | n+1 => 1 :: singletonSizes n

/-- The chronological indices of the singleton-block vertices. -/
noncomputable def singletonLabels : (n : ℕ) → Vertices (singletonSizes n) ≃ Fin n
  | 0 => by
    change PEmpty ≃ Fin 0
    exact Equiv.equivOfIsEmpty _ _
  | n+1 => by
    change (Vertices (singletonSizes n) ⊕ Fin 1) ≃ Fin (n+1)
    exact (Equiv.sumCongr (singletonLabels n) (Equiv.refl _)).trans finSumFinEquiv

private theorem singletonLabels_inl (n : ℕ) (i : Vertices (singletonSizes n)) :
    (singletonLabels (n+1) ((Sum.inl i : Vertices (singletonSizes n) ⊕ Fin 1))).val = (singletonLabels n i).val := by
  change (finSumFinEquiv (n := 1) (Sum.inl (singletonLabels n i))).val = _
  rfl

private theorem singletonLabels_inr (n : ℕ) (i : Fin 1) :
    (singletonLabels (n+1) ((Sum.inr i : Vertices (singletonSizes n) ⊕ Fin 1))).val = n := by
  have hi : i.val = 0 := by omega
  change (finSumFinEquiv (m := n) (Sum.inr i)).val = n
  change n + i.val = n
  omega

/-- The older endpoint joins the newer one at creation. Each later
singleton toggles this adjacency. -/
theorem singleton_adj_by_index (n : ℕ) (i j : Vertices (singletonSizes n)) :
    (fromReverse (singletonSizes n)).Adj i j ↔
      i ≠ j ∧ (n-1-max (singletonLabels n i).val (singletonLabels n j).val)%2 = 0 := by
  induction n with
  | zero => exact PEmpty.elim i
  | succ n ih =>
    change Vertices (singletonSizes n) ⊕ Fin 1 at i j
    rcases i with i | i <;> rcases j with j | j
    · have h1 : (singletonLabels (n+1) ((Sum.inl i))).val = (singletonLabels n i).val :=
        singletonLabels_inl n i
      have h2 : (singletonLabels (n+1) ((Sum.inl j))).val = (singletonLabels n j).val :=
        singletonLabels_inl n j
      rw [h1,h2]
      have hAdj : (fromReverse (singletonSizes (n+1))).Adj (.inl i) (.inl j) ↔
          i ≠ j ∧ ¬ (fromReverse (singletonSizes n)).Adj i j := by
        change ((fromReverse (singletonSizes n)).sum (⊤ : SimpleGraph (Fin 1)))ᶜ.Adj
          (.inl i) (.inl j) ↔ _
        simp [SimpleGraph.compl_adj]
      rw [hAdj,ih]
      have hlt : max (singletonLabels n i).val (singletonLabels n j).val < n :=
        max_lt (singletonLabels n i).isLt (singletonLabels n j).isLt
      constructor
      · rintro ⟨hn, hp⟩
        refine ⟨fun h => hn (Sum.inl.inj h),?_⟩
        have hpn : ¬ (n-1-max (singletonLabels n i).val (singletonLabels n j).val)%2 = 0 :=
          fun h => hp ⟨hn,h⟩
        omega
      · rintro ⟨hn,hp⟩
        refine ⟨fun h => hn (congrArg Sum.inl h),?_⟩
        intro he
        have he' := he.2
        omega
    · have h1 : (singletonLabels (n+1) ((Sum.inl i))).val = (singletonLabels n i).val :=
        singletonLabels_inl n i
      have h2 : (singletonLabels (n+1) ((Sum.inr j))).val = n := singletonLabels_inr n j
      rw [h1,h2,max_eq_right (singletonLabels n i).isLt.le]
      change ((fromReverse (singletonSizes n)).sum (⊤ : SimpleGraph (Fin 1)))ᶜ.Adj _ _ ↔ _
      simp [SimpleGraph.compl_adj, Sum.inl_ne_inr, Sum.inr_ne_inl]
      intro h
      cases h
    · have h1 : (singletonLabels (n+1) ((Sum.inr i))).val = n := singletonLabels_inr n i
      have h2 : (singletonLabels (n+1) ((Sum.inl j))).val = (singletonLabels n j).val :=
        singletonLabels_inl n j
      rw [h1,h2,max_eq_left (singletonLabels n j).isLt.le]
      change ((fromReverse (singletonSizes n)).sum (⊤ : SimpleGraph (Fin 1)))ᶜ.Adj _ _ ↔ _
      simp [SimpleGraph.compl_adj, Sum.inl_ne_inr, Sum.inr_ne_inl]
      intro h
      cases h
    · have he : i = j := Subsingleton.elim _ _
      subst j
      exact ⟨fun h => (h.ne rfl).elim,fun h => (h.1 rfl).elim⟩

end CGraphResolvent

open scoped BigOperators

namespace CGraphResolvent

private noncomputable def p (n j : ℕ) : ℝ :=
  if 2 ≤ j ∧ j < n then if j % 2 = 0 then 1/2 else -1/2 else 0

private noncomputable def w (n j : ℕ) : ℝ := p n (j+1) - p n j
private noncomputable def v (n j : ℕ) : ℝ := w n j - w n (j+1)

private theorem range_prefix (f : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    (∑ j ∈ Finset.range n, if j < i then f j else 0) = ∑ j ∈ Finset.range i, f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

private theorem range_suffix (f : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    (∑ j ∈ Finset.range n, if i ≤ j then f j else 0) =
      (∑ j ∈ Finset.range n, f j) - ∑ j ∈ Finset.range i, f j := by
  have hterm (j : ℕ) : (if i ≤ j then f j else 0) = f j - (if j < i then f j else 0) := by
    by_cases h : i ≤ j
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]
  simp only [hterm,Finset.sum_sub_distrib,range_prefix _ hi]

private theorem sum_w (n k : ℕ) : (∑ j ∈ Finset.range k, w n j) = p n k := by
  unfold w
  rw [Finset.sum_range_sub]
  simp [p]

private theorem sum_v (n k : ℕ) : (∑ j ∈ Finset.range k, v n j) = -w n k := by
  unfold v
  rw [Finset.sum_range_sub']
  simp [w,p]

/-- The adjacency matrix of an even antiregular graph, with the clique listed first. -/
def antiAdj (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  | .inl i, .inl j => if i = j then 0 else 1
  | .inl i, .inr j => if j ≤ i then 1 else 0
  | .inr i, .inl j => if i ≤ j then 1 else 0
  | .inr _, .inr _ => 0

theorem antiAdj_hermitian (n : ℕ) : (antiAdj n).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [antiAdj,Matrix.conjTranspose_apply,eq_comm]

noncomputable def trial (n : ℕ) (c : ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => v n i.val) (fun i => w n i.val / c)

private theorem left_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    (antiAdj n).mulVec (trial n c) (.inl i) = -(v n i.val) + p n (i.val+1)/c := by
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
  simp only [antiAdj,trial,Sum.elim_inl,Sum.elim_inr]
  have h (j : Fin n) : (if i = j then (0:ℝ) else 1) * v n j.val =
      v n j.val - (if i = j then v n j.val else 0) := by
    by_cases he : i = j <;> simp [he]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hzero : w n n = 0 := by unfold w p; simp
  rw [Fin.sum_univ_eq_sum_range (fun j => v n j),sum_v,hzero,neg_zero,zero_sub]
  congr 1
  simp only [ite_mul,one_mul,zero_mul,Fin.le_def]
  have hsum : (∑ j : Fin n, if j.val ≤ i.val then w n j.val / c else 0) =
      ∑ j ∈ Finset.range n, if j < i.val+1 then w n j / c else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val ≤ i.val
    · simp [hj,show j.val < i.val+1 by omega]
    · simp [hj,show ¬j.val < i.val+1 by omega]
  rw [hsum,range_prefix _ i.isLt,← Finset.sum_div,sum_w]

private theorem right_apply (n : ℕ) (c : ℝ) (i : Fin n) :
    (antiAdj n).mulVec (trial n c) (.inr i) = w n i.val := by
  rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
  simp only [antiAdj,trial,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,
    ite_mul,one_mul,zero_mul,Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val ≤ j then v n j else 0),
    range_suffix _ i.isLt.le,sum_v,sum_v]
  have hzero : w n n = 0 := by unfold w p; simp
  rw [hzero]
  ring

theorem trial_residual_right (n : ℕ) (c : ℝ) (hc : c ≠ 0) (i : Fin n) :
    (antiAdj n).mulVec (trial n c) (.inr i) - c * trial n c (.inr i) = 0 := by
  rw [right_apply]
  simp [trial,mul_div_cancel₀ _ hc]

theorem trial_residual_left (n : ℕ) (c : ℝ) (hc : c ≠ 0) (hpoly : c*(c+1) = 1/4)
    (i : Fin n) :
    (antiAdj n).mulVec (trial n c) (.inl i) - c * trial n c (.inl i) =
      (p n i.val + 2*p n (i.val+1) + p n (i.val+2))/(4*c) := by
  rw [left_apply]
  simp only [trial,Sum.elim_inl]
  apply (eq_div_iff (by positivity [hc] : (4:ℝ)*c ≠ 0)).2
  have hEq : c⁻¹*c = 1 := inv_mul_cancel₀ hc
  simp only [div_eq_mul_inv]
  dsimp [v,w]
  linear_combination
    (-4 * (p n (i.val+1) - p n i.val - (p n (i.val+1+1) - p n (i.val+1)))) * hpoly +
    (4 * p n (i.val+1)) * hEq

end CGraphResolvent

namespace CGraphResolvent

private theorem p_abs (n j : ℕ) : |p n j| ≤ 1/2 := by
  unfold p
  split_ifs <;> norm_num

private theorem p_flip (n j : ℕ) (hj : 2 ≤ j) (hj' : j+1 < n) :
    p n (j+1) = -p n j := by
  have ha : 2 ≤ j+1 ∧ j+1 < n := ⟨by omega,hj'⟩
  have hb : 2 ≤ j ∧ j < n := ⟨hj,by omega⟩
  by_cases hm : j % 2 = 0
  · have hne : (j+1)%2 ≠ 0 := by omega
    norm_num [p,ha,hb,hm,hne]
  · have he : (j+1)%2 = 0 := by omega
    norm_num [p,ha,hb,hm,he]

private theorem interior_terms (n j : ℕ) (hj : 2 ≤ j) (hj' : j+2 < n) :
    v n j ^ 2 = 4 ∧ p n j + 2*p n (j+1) + p n (j+2) = 0 := by
  have h1 := p_flip n j hj (by omega)
  have h2 := p_flip n (j+1) (by omega) hj'
  have hp : (p n j)^2 = 1/4 := by
    have hactive : 2 ≤ j ∧ j < n := ⟨hj,by omega⟩
    by_cases hm : j%2=0 <;> norm_num [p,hactive,hm]
  constructor
  · dsimp [v,w]
    rw [h2,h1]
    nlinarith
  · rw [h2,h1]
    ring

private theorem numerator_abs (n j : ℕ) : |p n j + 2*p n (j+1) + p n (j+2)| ≤ 2 := by
  calc
    _ ≤ |p n j + 2*p n (j+1)| + |p n (j+2)| := abs_add_le ..
    _ ≤ (|p n j| + |2*p n (j+1)|) + |p n (j+2)| :=
      add_le_add_left (abs_add_le ..) _
    _ ≤ 2 := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith [p_abs n j,p_abs n (j+1),p_abs n (j+2)]

/-- A constant bound on the squared residual and a growing lower bound
on the squared length of the trial vector. -/
theorem trial_estimate (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : c < -1)
    (hpoly : c*(c+1) = 1/4) :
    (∑ i, ((antiAdj n).mulVec (trial n c) i - c*trial n c i)^2) ≤ 1 ∧
    4*((n:ℝ)-4) ≤ ∑ i, (trial n c i)^2 := by
  classical
  have hcn : c ≠ 0 := by linarith
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [trial_residual_right n c hcn,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero,add_zero]
  constructor
  · simp only [trial_residual_left n c hcn hpoly]
    rw [Fin.sum_univ_eq_sum_range (fun j => ((p n j + 2*p n (j+1) + p n (j+2))/(4*c))^2)]
    let I := Finset.Ico 2 (n-2)
    have hpiece (j : ℕ) (hj : j ∈ Finset.range n) :
        ((p n j + 2*p n (j+1) + p n (j+2))/(4*c))^2 ≤
          if j ∈ I then 0 else 1/4 := by
      by_cases he : j ∈ I
      · have he' := Finset.mem_Ico.mp he
        have hz := (interior_terms n j he'.1 (by omega)).2
        simp [he,hz]
      · simp only [he,ite_false]
        have hcabs : 4 ≤ |4*c| := by rw [abs_of_neg (by linarith)]; linarith
        have hs : |(p n j + 2*p n (j+1) + p n (j+2))/(4*c)| ≤ 1/2 := by
          rw [abs_div]
          apply (div_le_iff₀ (abs_pos.mpr (by positivity [hcn]))).2
          linarith [numerator_abs n j]
        have hh := (sq_le_sq₀ (abs_nonneg _) (show (0:ℝ) ≤ 1/2 by norm_num)).2 hs
        rw [sq_abs] at hh
        nlinarith
    have hI : I ⊆ Finset.range n := by
      intro j hj
      have hh := Finset.mem_Ico.mp hj
      exact Finset.mem_range.mpr (by omega)
    have hset : (Finset.range n).filter (fun j => j ∉ I) = Finset.range n \ I := by
      ext j
      simp
    calc
      _ ≤ ∑ j ∈ Finset.range n, if j ∈ I then 0 else (1:ℝ)/4 :=
        Finset.sum_le_sum hpiece
      _ = ∑ j ∈ Finset.range n \ I, (1:ℝ)/4 := by
        rw [← hset,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ I <;> simp [hj]
      _ = 1 := by
        have hcard : (Finset.range n \ I).card = 4 := by
          rw [Finset.card_sdiff_of_subset hI,Finset.card_range,Nat.card_Ico]
          omega
        simp [hcard]
  · simp only [trial,Sum.elim_inl,Sum.elim_inr]
    rw [Fin.sum_univ_eq_sum_range (fun j => (v n j)^2)]
    have hsubset : Finset.Ico 2 (n-2) ⊆ Finset.range n := by
      intro j hj
      have hh := Finset.mem_Ico.mp hj
      exact Finset.mem_range.mpr (by omega)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (v n j)^2)
      hsubset (fun _ _ _ => sq_nonneg _)
    have hleft : ∑ j ∈ Finset.Ico 2 (n-2), (v n j)^2 = 4*((n:ℝ)-4) := by
      calc
        _ = ∑ j ∈ Finset.Ico 2 (n-2), (4:ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hh := Finset.mem_Ico.mp hj
          exact (interior_terms n j hh.1 (by omega)).1
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]
          have he : n-2-2 = n-4 := by omega
          rw [he,Nat.cast_sub hn]
          push_cast
          ring
    rw [hleft] at hsum
    have hpos : 0 ≤ ∑ i : Fin n, (w n i.val / c)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

end CGraphResolvent

open scoped BigOperators

namespace CGraphResolvent

/-- For a real symmetric matrix, a residual shorter than ε times the
trial vector's length gives an eigenvalue within ε of the trial value. -/
theorem eigenvalue_near_residual {V : Type} [Fintype V] (A : Matrix V V ℝ)
    (hA : A.IsHermitian) (s ε : ℝ) (hε : 0 < ε)
    (v : V → ℝ)
    (h : ∑ i, ((A.mulVec v) i - s * v i)^2 < ε^2 * ∑ i, (v i)^2) :
    ∃ lam : ℝ, |lam-s| < ε ∧ ∃ w : V → ℝ, w ≠ 0 ∧ A.mulVec w = lam • w := by
  classical
  let B := hA.eigenvectorBasis
  let L := A.toEuclideanLin
  let x := WithLp.toLp 2 v
  let y := L x - s • x
  have hL (i : V) : L (B i) = hA.eigenvalues i • B i := by
    ext j
    exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have hsum : L x = ∑ j, B.repr x j • (hA.eigenvalues j • B j) := by
    calc
      L x = L (∑ j, B.repr x j • B j) := congrArg L (B.sum_repr x).symm
      _ = _ := by simp only [map_sum,map_smul,hL]
  have hrep (i : V) : B.repr y i = (hA.eigenvalues i - s) * B.repr x i := by
    have hrepl : B.repr (L x) i = hA.eigenvalues i * B.repr x i := by
      rw [hsum,map_sum]
      simp [map_smul,B.repr_self,mul_comm,mul_left_comm]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne (Ne.symm hj)]
      · simp
    simp only [y,map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hrepl]
    ring
  have hx : ‖B.repr x‖ ^ 2 = ∑ i, (v i)^2 := by
    rw [B.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
  have hy : ‖B.repr y‖ ^ 2 = ∑ i, ((A.mulVec v) i - s * v i)^2 := by
    rw [B.repr.norm_map, EuclideanSpace.real_norm_sq_eq]
    rfl
  by_contra hn
  have hle (i : V) : ε ≤ |hA.eigenvalues i - s| := by
    apply le_of_not_gt
    intro hi
    apply hn
    exact ⟨hA.eigenvalues i,hi,⇑(B i),
      (WithLp.ofLp_eq_zero 2).ne.2 (B.orthonormal.ne_zero i),hA.mulVec_eigenvectorBasis i⟩
  have hsq (i : V) : ε^2 * (B.repr x i)^2 ≤ (B.repr y i)^2 := by
    rw [hrep,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs (hA.eigenvalues i - s)]
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).2 (hle i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsq i)
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    hx,hy] at hsum
  exact (not_le_of_gt h) hsum

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

private def parityIndex (n : ℕ) : Fin n ⊕ Fin n → Fin (2*n)
  | .inl i => ⟨2*i.val+1,by omega⟩
  | .inr i => ⟨2*i.val,by omega⟩

private theorem parityIndex_bijective (n : ℕ) : Function.Bijective (parityIndex n) := by
  constructor
  · intro i j h
    have hval := congrArg Fin.val h
    rcases i with i|i <;> rcases j with j|j <;> simp only [parityIndex] at hval
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro j
    have hj : j.val / 2 < n := by omega
    by_cases h : j.val % 2 = 0
    · exact ⟨Sum.inr ⟨j.val/2,hj⟩, Fin.ext (by simp only [parityIndex]; omega)⟩
    · exact ⟨Sum.inl ⟨j.val/2,hj⟩, Fin.ext (by simp only [parityIndex]; omega)⟩

private noncomputable def antiLabels (n : ℕ) :
    Fin n ⊕ Fin n ≃ Vertices (singletonSizes (2*n)) :=
  (Equiv.ofBijective (parityIndex n) (parityIndex_bijective n)).trans (singletonLabels (2*n)).symm

private theorem antiLabels_val (n : ℕ) (i : Fin n ⊕ Fin n) :
    (singletonLabels (2*n) (antiLabels n i)).val = (parityIndex n i).val := by
  simp [antiLabels]

theorem singleton_matrix_on_pairs (n : ℕ) (i j : Fin n ⊕ Fin n) :
    let G := fromReverse (singletonSizes (2*n))
    letI : DecidableRel G.Adj := Classical.decRel _
    G.adjMatrix ℝ (antiLabels n i) (antiLabels n j) = antiAdj n i j := by
  classical
  dsimp only
  rw [SimpleGraph.adjMatrix_apply]
  have he := singleton_adj_by_index (2*n) (antiLabels n i) (antiLabels n j)
  rw [antiLabels_val,antiLabels_val] at he
  have hinj : antiLabels n i ≠ antiLabels n j ↔ i ≠ j := by simp
  rw [hinj] at he
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i = j
      · subst j
        simp [antiAdj]
      · have hne : Sum.inl i ≠ (Sum.inl j : Fin n ⊕ Fin n) := fun g => h (Sum.inl.inj g)
        have ha : (fromReverse (singletonSizes (2*n))).Adj (antiLabels n (.inl i))
            (antiLabels n (.inl j)) := by
          apply he.mpr
          refine ⟨hne,?_⟩
          simp only [parityIndex]
          have hi := i.isLt
          have hj := j.isLt
          by_cases hij : i.val ≤ j.val
          · rw [max_eq_right (by omega)]
            omega
          · rw [max_eq_left (by omega)]
            omega
        simp [ha,antiAdj,h]
    | inr j =>
      have h : (fromReverse (singletonSizes (2*n))).Adj (antiLabels n (.inl i))
          (antiLabels n (.inr j)) ↔ j ≤ i := by
        rw [he]
        have hne : (Sum.inl i : Fin n ⊕ Fin n) ≠ .inr j := by intro h; cases h
        rw [and_iff_right hne]
        change (2*n-1-max (2*i.val+1) (2*j.val))%2=0 ↔ j.val ≤ i.val
        have hi := i.isLt
        have hj := j.isLt
        by_cases hij : j.val ≤ i.val
        · rw [max_eq_left (by omega)]
          omega
        · rw [max_eq_right (by omega)]
          omega
      simp [h,antiAdj]
  | inr i =>
    cases j with
    | inl j =>
      have h : (fromReverse (singletonSizes (2*n))).Adj (antiLabels n (.inr i))
          (antiLabels n (.inl j)) ↔ i ≤ j := by
        rw [he]
        have hne : (Sum.inr i : Fin n ⊕ Fin n) ≠ .inl j := by intro h; cases h
        rw [and_iff_right hne]
        change (2*n-1-max (2*i.val) (2*j.val+1))%2=0 ↔ i.val ≤ j.val
        have hi := i.isLt
        have hj := j.isLt
        by_cases hij : i.val ≤ j.val
        · rw [max_eq_right (by omega)]
          omega
        · rw [max_eq_left (by omega)]
          omega
      simp [h,antiAdj]
    | inr j =>
      have h : ¬(fromReverse (singletonSizes (2*n))).Adj (antiLabels n (.inr i))
          (antiLabels n (.inr j)) := by
        rw [he]
        simp only [parityIndex]
        have hi := i.isLt
        have hj := j.isLt
        by_cases hij : i.val ≤ j.val
        · rw [max_eq_right (by omega)]
          omega
        · rw [max_eq_left (by omega)]
          omega
      simp [h,antiAdj]

end CGraphResolvent

namespace CGraphResolvent

open MannaMandalTura.CGraphNegativeEccentricityGap

private theorem realized_from_prefix (xs : List ℕ) (hne : xs ≠ [])
    (hp : ∀ a ∈ xs, 0 < a) (mu : ℝ) (hmu : mu ≠ 0)
    (w : Vertices xs → ℝ) (hw0 : w ≠ 0)
    (hw : ((fromReverse xs).adjMatrix ℝ).mulVec w = mu • w) :
    realized (2*mu) := by
  classical
  cases xs with
  | nil => exact (hne rfl).elim
  | cons b rest =>
    let v : Vertices (b::rest) ⊕ Fin 1 → ℝ := Sum.elim w (fun _ => 0)
    have hv0 : v ≠ 0 := by
      intro he
      apply hw0
      funext i
      exact congrFun he (Sum.inl i)
    have hv : (((fromReverse (b::rest)).sum (⊤ : SimpleGraph (Fin 1))).adjMatrix ℝ).mulVec v
        = mu • v := by
      funext i
      rw [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]
      cases i with
      | inl i =>
        have he := congrFun hw i
        simpa [v,Matrix.mulVec_apply_eq_sum,SimpleGraph.adjMatrix_apply,SimpleGraph.sum_adj,
          ite_mul] using he
      | inr i =>
        simp [v,SimpleGraph.adjMatrix_apply,SimpleGraph.sum_adj]
    exact realize_from_sum 1 b rest zero_lt_one hp mu hmu v hv0 hv

private theorem singleton_mem (n : ℕ) (a : ℕ) (ha : a ∈ singletonSizes n) : a = 1 := by
  induction n with
  | zero => simp [singletonSizes] at ha
  | succ n ih =>
    change a ∈ 1 :: singletonSizes n at ha
    exact (List.mem_cons.mp ha).elim id ih

private theorem singleton_ne_nil {n : ℕ} (hn : 0 < n) : singletonSizes n ≠ [] := by
  cases n with
  | zero => omega
  | succ n => simp [singletonSizes]

private theorem realize_anti_eigenvalue (n : ℕ) (hn : 0 < n)
    (mu : ℝ) (hmu : mu ≠ 0) (w : Fin n ⊕ Fin n → ℝ) (hw0 : w ≠ 0)
    (hw : (antiAdj n).mulVec w = mu • w) :
    realized (2*mu) := by
  classical
  let E := antiLabels n
  let v : Vertices (singletonSizes (2*n)) → ℝ := w ∘ E.symm
  have hv0 : v ≠ 0 := by
    intro hv
    apply hw0
    funext i
    have he := congrFun hv (E i)
    simpa [v] using he
  have hv : ((fromReverse (singletonSizes (2*n))).adjMatrix ℝ).mulVec v = mu • v := by
    funext u
    obtain ⟨i,rfl⟩ := E.surjective u
    rw [Matrix.mulVec_apply_eq_sum,← Equiv.sum_comp E]
    have hE (j : Fin n ⊕ Fin n) : v (E j) = w j := by simp [v]
    have hM (j : Fin n ⊕ Fin n) :
        ((fromReverse (singletonSizes (2*n))).adjMatrix ℝ) (E i) (E j) =
          antiAdj n i j := by
      convert singleton_matrix_on_pairs n i j using 1
    simp only [hE,hM, Pi.smul_apply,smul_eq_mul]
    simpa [Matrix.mulVec_apply_eq_sum,Pi.smul_apply,smul_eq_mul] using congrFun hw i
  exact realized_from_prefix _ (singleton_ne_nil (by omega))
    (fun a ha => singleton_mem (2*n) a ha ▸ zero_lt_one) mu hmu v hv0 hv

/-- Eigenvalues approach the closed left endpoint from strictly below. -/
theorem left_sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ lam : ℝ, -1 - Real.sqrt 2 - ε < lam ∧ lam ≤ -1 - Real.sqrt 2 ∧ realized lam := by
  let c := (-1 - Real.sqrt 2)/2
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  have hc : c < -1 := by dsimp [c]; nlinarith
  have hpoly : c*(c+1) = 1/4 := by dsimp [c]; nlinarith
  let δ := min (ε/2) ((-1-c)/2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδsq : 0 < δ^2 := sq_pos_of_pos hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (4 + 1/(4*δ^2))
  have hn4R : (4:ℝ) < n := by
    have hfrac : 0 < 1/(4*δ^2) := by positivity
    linarith
  have hn4 : 4 ≤ n := by exact_mod_cast hn4R.le
  have hlen : 1 < δ^2 * (4*((n:ℝ)-4)) := by
    have hr' : 1/(4*δ^2) < (n:ℝ)-4 := by linarith
    have hm := (div_lt_iff₀ (show 0 < 4*δ^2 by positivity)).mp hr'
    nlinarith
  obtain ⟨hres,htrial⟩ := trial_estimate n hn4 c hc hpoly
  have hres' : (∑ i, ((antiAdj n).mulVec (trial n c) i - c*trial n c i)^2) <
      δ^2 * ∑ i, (trial n c i)^2 :=
    hres.trans_lt (hlen.trans_le (mul_le_mul_of_nonneg_left htrial hδsq.le))
  obtain ⟨mu,hmu,w,hw0,hw⟩ :=
    eigenvalue_near_residual _ (antiAdj_hermitian n) c δ hδ (trial n c) hres'
  obtain ⟨hmlo,hmhi⟩ := abs_lt.mp hmu
  have hδlo : δ ≤ ε/2 := min_le_left _ _
  have hδhi : δ ≤ (-1-c)/2 := min_le_right _ _
  have h2 : 2*mu < -2 := by linarith
  have hreal := realize_anti_eigenvalue n (by omega) mu (by linarith) w hw0 hw
  refine ⟨2*mu, ?_, ?_,hreal⟩
  · dsimp [c] at hmlo
    linarith
  · by_contra! hl
    exact gap_closed_left (2*mu) hl.le h2 hreal

end CGraphResolvent

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, CGraphResolvent.left_sharp, CGraphResolvent.right_endpoint⟩
  intro lam hleft hright
  exact CGraphResolvent.gap_closed_left lam hleft.le hright
