import Target
import Contraction

/- Nechita and Laurent, arXiv:2612.36545v1, Theorem 5.3.
   Track both squared deviations in the proof, avoiding eigenvalues. -/
namespace AxesEq
open Finset
abbrev Family := Fin 6 → Fin 3 → ℝ

def Contract : Prop :=
  ∀ u : Family, (∀ i, vdot (u i) (u i) = 1) →
    cut (fun i j => ((if i = j then 1 else 0) + 2 * corr u i j) / 3)

lemma norm_sq (x : Fin 3 → ℝ) : vlen x ^ 2 = vdot x x := by
  apply Real.sq_sqrt
  exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma norm_pos (x : Fin 3 → ℝ) : 0 ≤ vlen x := Real.sqrt_nonneg _

lemma unit_scale (a : ℝ) (u : Fin 3 → ℝ) :
    vdot (a • u) (a • u) = a ^ 2 * vdot u u := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma zero_iff (x : Fin 3 → ℝ) : vlen x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have e := norm_sq x
    rw [h, zero_pow (by decide : 2 ≠ 0), eq_comm] at e
    have z := (sum_eq_zero_iff_of_nonneg (fun (i : Fin 3) _ => mul_self_nonneg (x i))).mp e
    funext i
    simpa using z i (mem_univ _)
  · rintro rfl
    simp [vlen,vdot]

lemma normalize (x : Family) :
    ∃ u : Family, ∀ i, vdot (u i) (u i) = 1 ∧ x i = vlen (x i) • u i := by
  suffices h : ∀ i, ∃ v : Fin 3 → ℝ, vdot v v = 1 ∧ x i = vlen (x i) • v by
    exact Classical.axiomOfChoice h
  intro i
  by_cases hi : vlen (x i) = 0
  · exact ⟨![1, 0, 0], by norm_num [vdot, Fin.sum_univ_succ], by rw [hi,zero_smul,(zero_iff _).mp hi]⟩
  · refine ⟨(vlen (x i))⁻¹ • x i,?_,by rw [smul_inv_smul₀ hi]⟩
    rw [unit_scale, ← norm_sq]
    field_simp

lemma sq_bound (x : Family) (e : Fin 6 → Bool) :
    vdot (vsum x e) (vsum x e) ≤ biggest x ^ 2 := by
  rw [← norm_sq]
  exact pow_le_pow_left₀ (norm_pos _) (le_sup' (fun e => vlen (vsum x e)) (mem_univ e)) 2

lemma expand (x : Family) (e : Fin 6 → Bool) :
    vdot (vsum x e) (vsum x e) =
      ∑ i, ∑ j, sgn (e i) * sgn (e j) * vdot (x i) (x j) := by
  simp only [vdot,vsum,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma average {C : Matrix (Fin 6) (Fin 6) ℝ} (h : cut C) (x : Family) :
    (∑ i, ∑ j, C i j * vdot (x i) (x j)) ≤ biggest x ^ 2 := by
  obtain ⟨w,hw,ht,he⟩ := h
  calc
    _ = ∑ e, w e * vdot (vsum x e) (vsum x e) := by
      simp only [he, sum_mul, expand, mul_sum]
      rw [sum_comm (f := fun e i => ∑ j, w e * (sgn (e i) * sgn (e j) * vdot (x i) (x j)))]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun e _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ e, w e * biggest x ^ 2 :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sq_bound x e) (hw e)
    _ = _ := by rw [← sum_mul,ht,one_mul]

noncomputable def energy (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ k, ∑ l, (B k l)^2

lemma frame_energy (u : Family) (a : Fin 6 → ℝ) :
    energy (frame u a) = ∑ i, ∑ j, a i * a j * (corr u i j)^2 := by
  simp only [energy,frame,corr,pow_two,sum_mul_sum]
  simp only [mul_sum]
  have swap {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    have move {γ δ : Type} [Fintype γ] [Fintype δ] (g : γ → γ → δ → ℝ) :
        (∑ i, ∑ j, ∑ k, g i j k) = ∑ k, ∑ i, ∑ j, g i j k := by
      rw [sum_comm (s := (univ : Finset δ)) (t := (univ : Finset γ))]
      exact sum_congr rfl fun i _ => sum_comm
    rw [move]
    exact sum_congr rfl fun k _ => move (fun i j l => f i j k l)
  rw [swap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

lemma frame_trace {u : Family} (hu : ∀ i, vdot (u i) (u i) = 1) (a : Fin 6 → ℝ) :
    ∑ k, frame u a k k = ∑ i, a i := by
  unfold frame
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  exact (congrArg (a i * ·) (hu i)).trans (mul_one _)

lemma cut_bound (fac : Contract) {u x : Family} (hu : ∀ i, vdot (u i) (u i) = 1)
    (a : Fin 6 → ℝ) (hx : ∀ i, x i = a i • u i) :
    quadSum x + 2 * energy (frame u a) ≤ 3 * biggest x ^ 2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (average (fac u hu) x) (by norm_num : (0:ℝ) ≤ 3))
  apply le_of_eq
  have e (i j : Fin 6) : vdot (x i) (x j) = a i * a j * corr u i j := by
    rw [hx i,hx j]
    simp only [vdot,corr,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [quadSum, frame_energy, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  conv_lhs =>
    lhs
    rw [show vdot (x i) (x i) = ∑ j, (if i = j then (1:ℝ) else 0) * vdot (x i) (x j) by
      simp [ite_mul]]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [e]
  ring

lemma energy_gap (B : Matrix (Fin 3) (Fin 3) ℝ) (L : ℝ)
    (tr : ∑ k, B k k = L) :
    energy B - L^2 / 3 = ∑ k, ∑ l, (B k l - (if k = l then L/3 else 0))^2 := by
  have row (k : Fin 3) :
      (∑ l, (B k l - (if k = l then L/3 else 0))^2) =
        (∑ l, (B k l)^2) + ((L/3)^2 - 2*(L/3)*B k k) := by
    have e (l : Fin 3) : (B k l - (if k = l then L/3 else 0))^2 =
        (B k l)^2 + (if k = l then (L/3)^2 - 2*(L/3)*B k k else 0) := by
      split
      · subst l; ring
      · ring
    simp [e,sum_add_distrib]
  simp_rw [row]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum,tr]
  simp [energy]
  ring

lemma quad_gap (x : Family) :
    quadSum x - lengthSum x ^ 2 / 6 = ∑ i, (vlen (x i) - lengthSum x / 6)^2 := by
  have e (i : Fin 6) : (vlen (x i) - lengthSum x / 6)^2 =
      vdot (x i) (x i) - (lengthSum x/3)*vlen (x i) + (lengthSum x/6)^2 := by
    rw [← norm_sq]; ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp [quadSum,lengthSum]
  ring

lemma estimates (fac : Contract) {x u : Family}
    (hu : ∀ i, vdot (u i) (u i) = 1 ∧ x i = vlen (x i) • u i) :
    (∑ i, (vlen (x i) - lengthSum x / 6)^2) +
      2 * (∑ k, ∑ l, (frame u (fun i => vlen (x i)) k l -
        (if k = l then lengthSum x/3 else 0))^2) ≤
      3 * biggest x ^ 2 - 5 * lengthSum x ^ 2 / 6 := by
  have unit := fun i => (hu i).1
  have tr := frame_trace unit (fun i => vlen (x i))
  rw [← quad_gap, ← energy_gap _ (lengthSum x) tr]
  linarith only [cut_bound fac unit (fun i => vlen (x i)) (fun i => (hu i).2)]

lemma unit_len {x u : Family} {a : ℝ} (ha : 0 < a)
    (hu : ∀ i, vdot (u i) (u i) = 1 ∧ x i = a • u i) (i : Fin 6) :
    vlen (x i) = a := by
  have e := norm_sq (x i)
  rw [(hu i).2, unit_scale, (hu i).1, mul_one] at e
  exact (sq_eq_sq₀ (norm_pos _) ha.le).mp (by rw [(hu i).2]; exact e)

lemma scaled {x u : Family} {a : ℝ} (hx : ∀ i, x i = a • u i) (e : Fin 6 → Bool) :
    vdot (vsum x e) (vsum x e) = a^2 * vdot (vsum u e) (vsum u e) := by
  have eq : vsum x e = a • vsum u e := by
    funext k
    simp only [vsum,hx,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [eq, unit_scale]

lemma M_nonneg (x : Family) : 0 ≤ biggest x :=
  (norm_pos (vsum x (fun _ => false))).trans
    (le_sup' (fun e => vlen (vsum x e)) (mem_univ _))

lemma iff_sq (x : Family) :
    lengthSum x = 6 / Real.sqrt 10 * biggest x ↔
      5 * lengthSum x ^ 2 = 18 * biggest x ^ 2 := by
  have l : 0 ≤ lengthSum x := sum_nonneg fun i _ => norm_pos _
  have h : 0 < Real.sqrt 10 := by positivity
  have m := M_nonneg x
  rw [← sq_eq_sq₀ l (by positivity : 0 ≤ 6 / Real.sqrt 10 * biggest x),
    mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  constructor <;> intro e <;> linarith

theorem equality (fac : Contract) {x u : Family}
    (hu : ∀ i, vdot (u i) (u i) = 1 ∧ x i = vlen (x i) • u i)
    (h : lengthSum x = 6 / Real.sqrt 10 * biggest x) :
    (∀ i, vlen (x i) = lengthSum x/6) ∧
    (∀ k l, frame u (fun i => vlen (x i)) k l =
      if k = l then lengthSum x/3 else 0) := by
  let A := fun i => (vlen (x i) - lengthSum x / 6)^2
  let B := fun k l => (frame u (fun i => vlen (x i)) k l -
        (if k = l then lengthSum x/3 else 0))^2
  have p (i) (_ : i ∈ univ) : 0 ≤ A i := sq_nonneg _
  have q (k l) (_ : l ∈ univ) : 0 ≤ B k l := sq_nonneg _
  have r (k) (_ : k ∈ univ) : 0 ≤ ∑ l, B k l := sum_nonneg (q k)
  have s : (∑ i, A i) + 2 * (∑ k, ∑ l, B k l) ≤ 0 :=
    (estimates fac hu).trans (by linarith only [(iff_sq x).mp h])
  have a := (sum_eq_zero_iff_of_nonneg p).mp
    (show ∑ i, A i = 0 by linarith only [s,sum_nonneg p,sum_nonneg r])
  have b := (sum_eq_zero_iff_of_nonneg r).mp
    (show ∑ k, ∑ l, B k l = 0 by linarith only [s,sum_nonneg p,sum_nonneg r])
  exact ⟨fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp (a i (mem_univ _))),
    fun k l => sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (q k)).mp (b k (mem_univ _)) l (mem_univ _)))⟩

lemma length_eq {x u : Family} {a : ℝ} (ha : 0 < a)
    (hu : ∀ i, vdot (u i) (u i) = 1 ∧ x i = a • u i) : lengthSum x = 6*a := by
  simp [lengthSum,unit_len ha hu]

theorem sufficient (fac : Contract) {x u : Family} {a : ℝ} (ha : 0 < a)
    (hu : ∀ i, vdot (u i) (u i) = 1 ∧ x i = a • u i)
    (h : ∀ e, vdot (vsum u e) (vsum u e) ≤ 10) :
    lengthSum x = 6 / Real.sqrt 10 * biggest x := by
  have b : biggest x ≤ Real.sqrt (a^2 * 10) := by
    apply sup'_le
    intro e _
    apply Real.sqrt_le_sqrt
    rw [scaled (u:=u) (a:=a) (fun i => (hu i).2)]
    exact mul_le_mul_of_nonneg_left (h e) (sq_nonneg _)
  have c := pow_le_pow_left₀ (M_nonneg x) b 2
  rw [Real.sq_sqrt (by positivity)] at c
  obtain ⟨v,hv⟩ := normalize x
  have lo := estimates fac hv
  have d : 0 ≤ 3 * biggest x ^ 2 - 5 * lengthSum x ^ 2 / 6 :=
    le_trans (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))) lo
  rw [iff_sq]
  rw [length_eq ha hu] at d ⊢
  linarith

theorem result (fac : Contract) : (∀ x : Fin 6 → Fin 3 → ℝ, x ≠ 0 →
         (lengthSum x = (6 / Real.sqrt 10) * biggest x ↔
           ∃ (ell : ℝ) (u : Fin 6 → Fin 3 → ℝ), 0 < ell ∧
             (∀ i, vdot (u i) (u i) = 1 ∧ x i = ell • u i) ∧
             ∀ e, vdot (vsum u e) (vsum u e) ≤ 10) ∧
         (lengthSum x = (6 / Real.sqrt 10) * biggest x →
           ∀ (ell : ℝ) (u : Fin 6 → Fin 3 → ℝ), 0 < ell →
             (∀ i, vdot (u i) (u i) = 1 ∧ x i = ell • u i) →
             frame u (fun _ => 1) = (2 : ℝ) • 1)) := by
  intro x hx
  constructor
  · constructor
    · intro eq
      obtain ⟨u,hu⟩ := normalize x
      have len := (equality fac hu eq).1
      let a := lengthSum x/6
      have pos : 0 < a := by
        have h : 0 ≤ a := (norm_pos (x 0)).trans (len 0).le
        exact h.lt_of_ne fun zero => hx (by
          funext i
          exact (zero_iff _).mp ((len i).trans zero.symm))
      have h : ∀ i, vdot (u i) (u i) = 1 ∧ x i = a • u i :=
        fun i => ⟨(hu i).1,by rw [← show vlen (x i) = a from len i]; exact (hu i).2⟩
      refine ⟨a,u,pos,h,fun e => ?_⟩
      have sq := (iff_sq x).mp eq
      rw [length_eq pos h] at sq
      have ub := sq_bound x e
      rw [scaled (u:=u) (a:=a) (fun i => (h i).2)] at ub
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
      linarith only [ub,sq]
    · rintro ⟨a,u,ha,hu,h⟩
      exact sufficient fac ha hu h
  · intro eq a u ha hu
    have n : ∀ i, vdot (u i) (u i) = 1 ∧ x i = vlen (x i) • u i :=
      fun i => ⟨(hu i).1,by rw [unit_len ha hu]; exact (hu i).2⟩
    ext k l
    have b := (equality fac n eq).2 k l
    have scale : frame u (fun i => vlen (x i)) k l = a * frame u (fun _ => 1) k l := by
      simp only [frame,unit_len ha hu,mul_sum,one_mul,mul_assoc]
    rw [scale,length_eq ha hu] at b
    apply mul_left_cancel₀ ha.ne'
    rw [b,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> ring

/-- The purely polyhedral implication needed from Theorem 3.4(b).
    The finite test includes the signed permutations of (1,1,1,0,0,0),
    (1,1,1,1,1,0) and (2,1,1,1,1,1). -/

theorem of_elliptope (h : ∀ X : Matrix (Fin 6) (Fin 6) ℝ,
    X.PosSemidef → (∀ i, X i i = 1) → cut ((1/3 : ℝ) • 1 + (2/3 : ℝ) • X)) :
    (∀ x : Fin 6 → Fin 3 → ℝ, x ≠ 0 →
         (lengthSum x = (6 / Real.sqrt 10) * biggest x ↔
           ∃ (ell : ℝ) (u : Fin 6 → Fin 3 → ℝ), 0 < ell ∧
             (∀ i, vdot (u i) (u i) = 1 ∧ x i = ell • u i) ∧
             ∀ e, vdot (vsum u e) (vsum u e) ≤ 10) ∧
         (lengthSum x = (6 / Real.sqrt 10) * biggest x →
           ∀ (ell : ℝ) (u : Fin 6 → Fin 3 → ℝ), 0 < ell →
             (∀ i, vdot (u i) (u i) = 1 ∧ x i = ell • u i) →
             frame u (fun _ => 1) = (2 : ℝ) • 1)) := by
  apply result
  intro u hu
  let A : Matrix (Fin 6) (Fin 3) ℝ := u
  have p : (corr u).PosSemidef := by
    have e : corr u = A * A.conjTranspose := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply,star_trivial]
      rfl
    rw [e]
    exact Matrix.posSemidef_self_mul_conjTranspose A
  have e : (fun i j => ((if i = j then 1 else 0) + 2 * corr u i j)/3) =
      (1/3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (2/3 : ℝ) • corr u := by
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    ring
  rw [e]
  exact h _ p hu

end AxesEq
