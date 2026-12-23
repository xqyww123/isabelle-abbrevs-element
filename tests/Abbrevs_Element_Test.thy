theory Abbrevs_Element_Test
  imports Main
begin

ML \<open>
structure Abbrevs_Test =
struct

fun check name ok =
  if ok then () else error ("Abbrevs_Element_Test: " ^ name);

fun same name th th' =
  check name (Thm.prop_of th aconv Thm.prop_of th');

fun same_locale thy loc loc' =
  let
    fun terms (Element.Assumes asms) = maps (map fst o snd) asms
      | terms (Element.Defines defs) = map (fst o snd) defs
      | terms _ = error "Unexpected element in locale hypotheses";
    fun hyps name = maps terms (Locale.hyp_spec_of thy name);
  in
    check (loc ^ ": parameters")
      (eq_list (eq_pair (op =) Mixfix.equal)
        (Locale.params_of thy loc, Locale.params_of thy loc'));
    check (loc ^ ": hypotheses") (eq_list (op aconv) (hyps loc, hyps loc'))
  end;

fun same_class thy c c' =
  (same_locale thy c c';
   check (c ^ ": base sort") (Class.base_sort thy c = Class.base_sort thy c');
   check (c ^ ": superclasses")
     (sort_strings (Sign.super_classes thy c) =
      sort_strings (Sign.super_classes thy c')));

fun run thy text =
  let
    val trs = Outer_Syntax.parse_text thy
      (K {skip_theory = false, theory = thy}) Position.none text;
    val st = Toplevel.make_state (SOME (Context.Theory thy));
  in fold Toplevel.command_exception trs st end;

fun message (Runtime.EXCURSION_FAIL (exn, _)) = message exn
  | message exn = Protocol_Message.clean_output (Runtime.exn_message exn);

fun refusal thy text =
  (case Exn.result (run thy) text of
    Exn.Res _ => NONE
  | Exn.Exn exn => SOME (message exn));

fun expect thy matches text =
  (case refusal thy text of
    NONE => error ("Expected refusal:\n" ^ text)
  | SOME msg =>
      if matches msg then ()
      else error ("Unexpected refusal:\n" ^ text ^ "\n" ^ msg));

fun exact thy expected = expect thy (fn msg => msg = expected);

(*Compare the complete diagnostic in the current print mode.*)
fun like thy control =
  (case refusal thy control of
    NONE => error ("Expected refusal of control: " ^ control)
  | SOME msg => exact thy msg);

fun type_error thy = expect thy (String.isPrefix "Type unification failed");

fun unbound thy x = exact thy ("Unbound schematic variable: ?" ^ x);

(*Observe only this thread; forward every warning to the original output.*)
fun warnings_of thy text =
  let
    val me = Isabelle_Thread.self ();
    val seen = Unsynchronized.ref ([]: string list);
    val output = ! Private_Output.warning_fn;
    fun observe ss =
      (if Isabelle_Thread.is_self me then
         seen := Protocol_Message.clean_output (implode ss) :: ! seen
       else ();
       output ss);
    val _ = Unsynchronized.setmp Private_Output.warning_fn observe (run thy) text;
  in rev (! seen) end;

fun warnings thy expected text =
  let val actual = warnings_of thy text in
    if actual = expected then ()
    else error ("Unexpected warnings:\n" ^ text ^ "\n" ^ cat_lines actual)
  end;

(*Several readings type-check.*)
fun ambiguous thy = expect thy (String.isSubstring "terms are type correct");

end;
\<close>


section \<open>Statements and proofs\<close>

(*1, 27*)
lemma successor:
  fixes x :: nat
  abbrevs ?y = "x + 1"
  shows "x < ?y"
proof -
  have "?y = x + 1" by (rule refl)
  show ?thesis by simp
qed

lemma successor_explicit:
  fixes x :: nat
  shows "x < x + 1"
  by simp

ML_val \<open>
  Abbrevs_Test.same "1" @{thm successor} @{thm successor_explicit}
\<close>

(*2*)
lemma two_clauses:
  fixes x :: nat
  abbrevs ?a = "x + 1" and ?b = "x + 2"
  assumes h: "?a < ?b"
  defines "d \<equiv> ?a"
  shows "d < ?b"
  unfolding d_def by (rule h)

lemma two_clauses_explicit:
  fixes x :: nat
  assumes h: "x + 1 < x + 2"
  defines "d \<equiv> x + 1"
  shows "d < x + 2"
  unfolding d_def by (rule h)

ML_val \<open>
  Abbrevs_Test.same "2" @{thm two_clauses} @{thm two_clauses_explicit}
\<close>

(*3*)
lemma obtain_successor:
  fixes n :: nat
  abbrevs ?y = "n + 1"
  obtains z where "z = ?y"
  by (rule that, rule refl)

lemma obtain_successor_explicit:
  fixes n :: nat
  obtains z where "z = n + 1"
  by (rule that, rule refl)

lemma obtain_no_capture:
  abbrevs ?y = "x + 1"
  obtains x where "x = ?y"
  by (rule that, rule refl)

lemma obtain_no_capture_explicit:
  obtains z where "z = x + 1"
  by (rule that, rule refl)

ML_val \<open>
  Abbrevs_Test.same "3a" @{thm obtain_successor} @{thm obtain_successor_explicit};
  Abbrevs_Test.same "3b" @{thm obtain_no_capture} @{thm obtain_no_capture_explicit}
\<close>

(*4, 5*)
lemma infer_later:
  fixes x
  abbrevs ?y = "x"
  assumes h: "x = (0::nat)"
  shows "?y = 0"
  by (rule h)

lemma numeral:
  fixes x :: nat
  abbrevs ?y = "x"
  assumes h: "x = 1"
  shows "?y = 1"
  by (rule h)

(*6, 28, 42*)
lemma polymorphic_zero:
  abbrevs ?z = "0"
  shows "?z = (0::nat) \<and> ?z = (0::int)"
proof -
  have n: "?z = (0::nat)" by (rule refl)
  have i: "?z = (0::int)" by (rule refl)
  show ?thesis by (rule conjI[OF n i])
qed

lemma polymorphic_zero_explicit:
  "0 = (0::nat) \<and> 0 = (0::int)"
  by (intro conjI refl)

ML_val \<open>
  Abbrevs_Test.same "6" @{thm polymorphic_zero} @{thm polymorphic_zero_explicit}
\<close>

(*7*)
lemma successive_elements:
  fixes x :: nat
  abbrevs ?a = "x + 1"
  abbrevs ?b = "Suc ?a"
  shows "?b = Suc (x + 1)"
  by (rule refl)

(*8*)
ML_val \<open>
  val reject = Abbrevs_Test.unbound \<^theory> "a";
  val _ = List.app reject
    [\<^verbatim>\<open>lemma abbrevs ?a = "x" and ?b = "?a" shows "?b = x"\<close>,
     \<^verbatim>\<open>lemma abbrevs ?b = "?a" and ?a = "x" shows "?b = x"\<close>,
     \<^verbatim>\<open>lemma fixes x :: nat abbrevs ?a = "x" and ?b = "?a" shows "?b = 1"\<close>,
     \<^verbatim>\<open>lemma abbrevs ?a = "x" and ?b = "?a" shows True\<close>]
\<close>

(*9*)
lemma rebind:
  fixes x :: nat
  abbrevs ?a = "x"
  assumes h: "?a = x"
  abbrevs ?a = "Suc ?a"
  shows "?a = Suc x"
proof -
  have "x = x" by (rule h)
  have "?a = Suc x" by (rule refl)
  show ?thesis by (rule refl)
qed

(*10*)
lemma binder_scope:
  fixes x :: nat
  abbrevs ?y = "x + 1"
  shows "\<not> (\<forall>x. ?y > x)"
  by (metis less_irrefl)

lemma binder_explicit:
  fixes x :: nat
  shows "\<not> (\<forall>z. x + 1 > z)"
  by (metis less_irrefl)

ML_val \<open>
  Abbrevs_Test.same "10" @{thm binder_scope} @{thm binder_explicit}
\<close>

(*11, 12*)
lemma constrained:
  fixes x
  abbrevs ?y = "x"
  shows "(?y :: nat) = x"
  by (rule refl)

lemma indices:
  fixes x :: nat
  abbrevs ?y1 = "x" and ?y.2 = "Suc x"
  shows "?y1 = x \<and> ?y.2 = Suc x"
  by (intro conjI refl)

(*13*)
lemma conclusion_pattern:
  fixes x :: nat
  abbrevs ?y = "x + 1"
  shows "x < ?y" (is "_ < ?r")
proof -
  have "?r = x + 1" by (rule refl)
  show ?thesis by simp
qed

lemma conclusion_rebind:
  fixes x :: nat
  abbrevs ?y = "x + 1"
  shows "x < x + 2" (is "_ < ?y")
proof -
  have "?y = x + 2" by (rule refl)
  show ?thesis by simp
qed

(*14, 15*)
ML_val \<open>
  Abbrevs_Test.unbound \<^theory> "y"
    \<^verbatim>\<open>lemma assumes "?y = (0::nat)" abbrevs ?y = "0::nat" shows True\<close>;
  Abbrevs_Test.like \<^theory> \<^verbatim>\<open>term "Suc True"\<close>
    \<^verbatim>\<open>lemma abbrevs ?y = "Suc True" shows True\<close>
\<close>

(*16*)
consts ae_overloaded :: "'a"

definition ae_nat :: nat where "ae_nat = 0"
definition ae_int :: int where "ae_int = 0"

adhoc_overloading ae_overloaded \<rightleftharpoons> ae_nat ae_int

ML_val \<open>
  Abbrevs_Test.like \<^theory> \<^verbatim>\<open>term "ae_overloaded"\<close>
    \<^verbatim>\<open>lemma abbrevs ?a = "ae_overloaded" shows "?a + (1::nat) = 1"\<close>
\<close>

lemma overload_explicit: "ae_overloaded + (1::nat) = 1"
  by (simp add: ae_nat_def)

lemma overload_constrained:
  abbrevs ?a = "ae_overloaded :: nat"
  shows "?a + (1::nat) = 1"
  by (simp add: ae_nat_def)

ML_val \<open>
  Abbrevs_Test.same "16" @{thm overload_constrained} @{thm overload_explicit}
\<close>

(*17, 18*)
ML_val \<open>
  Abbrevs_Test.like \<^theory> \<^verbatim>\<open>lemma fixes x :: nat shows "x + 1 = True"\<close>
    \<^verbatim>\<open>lemma fixes x :: nat abbrevs ?y = "x + 1" shows "?y = True"\<close>;
  Abbrevs_Test.unbound \<^theory> "c"
    \<^verbatim>\<open>schematic_goal fixes x :: nat abbrevs ?l = "?c * x" shows "?l = x"\<close>
\<close>

lemma override_pattern:
  assumes "(0::nat) = 0" (is "_ = ?k")
  assumes h: "?k = (0::nat)"
  abbrevs ?k = True
  shows ?k
proof -
  have "(0::nat) = 0" by (rule h)
  term ?k
  show ?k by simp
qed

lemma override_pattern_poly:
  assumes "(0::nat) = 0" (is "_ = ?k")
  assumes "?k = (0::nat)"
  abbrevs ?k = "0"
  shows True
proof -
  have "?k = (0::int)" by (rule refl)
  have "?k = (0::nat)" by (rule refl)
  show True ..
qed

abbreviation ae_discard :: "nat \<Rightarrow> bool" where "ae_discard n \<equiv> True"
context abbrevs ?a = "2::nat"
begin
lemma erased_direct:
  abbrevs ?a = "1::nat"
  assumes True (is "(\<lambda>_::nat. True) ?a")
  shows "?a = 2"
proof -
  have "?a = (1::nat)" by (rule refl)
  show ?thesis by (rule refl)
qed
lemma erased_curried:
  abbrevs ?a = "1::nat"
  assumes True (is "(\<lambda>_::nat. \<lambda>_::nat. True) 0 ?a")
  shows "?a = 2"
proof -
  have "?a = (1::nat)" by (rule refl)
  show ?thesis by (rule refl)
qed
lemma erased_constant:
  abbrevs ?a = "1::nat"
  assumes True (is "ae_discard ?a")
  shows "?a = 2"
proof -
  have "?a = (1::nat)" by (rule refl)
  show ?thesis by (rule refl)
qed
lemma erased_control:
  assumes True (is "ae_discard ?a")
  shows "?a = 2" by (rule refl)
end
lemma mixed_pattern:
  abbrevs ?a = "1::nat"
  assumes "(2::nat) = 2" (is "?a = (\<lambda>_::nat. 2) ?a")
  shows "?a = (2::nat)" by (rule refl)

(*19, 29*)
lemma assumption_rebind:
  fixes a b :: nat
  abbrevs ?x = "a"
  assumes "b = b" (is "_ = ?x") and "?x = a"
  assumes "?x = ?x"
  shows "?x = b"
proof -
  have "a = a" by (rule assms(2))
  have "b = b" by (rule assms(3))
  have "?x = b" by (rule refl)
  show ?thesis by (rule refl)
qed

lemma assumption_rebind_explicit:
  fixes a b :: nat
  defines "d \<equiv> a" (is "_ \<equiv> ?x")
  assumes "b = b" (is "_ = ?x") and "?x = a"
  assumes "?x = ?x"
  shows "?x = b"
  by (rule refl)

lemma definition_rebind:
  fixes a b :: nat
  abbrevs ?x = "a"
  defines "d \<equiv> b" (is "_ \<equiv> ?x")
  assumes h: "?x = b"
  shows "?x = b"
proof -
  have "b = b" by (rule h)
  have "?x = b" by (rule refl)
  show ?thesis by (rule refl)
qed

lemma definition_rebind_explicit:
  fixes a b :: nat
  defines "c \<equiv> a" (is "_ \<equiv> ?x")
  defines "d \<equiv> b" (is "_ \<equiv> ?x")
  assumes h: "?x = b"
  shows "?x = b"
  by (rule h)

ML_val \<open>
  Abbrevs_Test.same "19a"
    @{thm assumption_rebind} @{thm assumption_rebind_explicit};
  Abbrevs_Test.same "19b"
    @{thm definition_rebind} @{thm definition_rebind_explicit}
\<close>

(*20a*)
lemma meta_prop:
  abbrevs ?H = "A \<Longrightarrow> B"
  assumes h: "PROP ?H"
  shows "A \<Longrightarrow> B"
  by (rule h)

lemma meta_prop_explicit:
  assumes h: "A \<Longrightarrow> B"
  shows "A \<Longrightarrow> B"
  by (rule h)

ML_val \<open>
  Abbrevs_Test.same "20a" @{thm meta_prop} @{thm meta_prop_explicit};
  Abbrevs_Test.like \<^theory>
    \<^verbatim>\<open>lemma assumes "Trueprop (A \<Longrightarrow> B)" shows True\<close>
    \<^verbatim>\<open>lemma abbrevs ?H = "A \<Longrightarrow> B" assumes "?H" shows True\<close>
\<close>

(*20b*)
definition ae_left_nat :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  where "ae_left_nat x y = x"

definition ae_left_int :: "int \<Rightarrow> int \<Rightarrow> int"
  where "ae_left_int x y = x"

notation ae_left_nat (infixl "\<oplus>" 65)
  and ae_left_int (infixl "\<oplus>" 65)

ML_val \<open>
  val _ = Abbrevs_Test.ambiguous \<^theory>
    \<^verbatim>\<open>lemma fixes x :: nat shows "?a \<oplus> ?a = ?a"\<close>;
  val _ = Abbrevs_Test.expect \<^theory>
    (fn msg => String.isSubstring "Type unification failed" msg andalso
      not (String.isSubstring "terms are type correct" msg))
    \<^verbatim>\<open>lemma fixes x :: bool abbrevs ?a = "x" shows "?a \<oplus> ?a = ?a"\<close>;
  val _ = Abbrevs_Test.like \<^theory>
    \<^verbatim>\<open>lemma fixes x :: nat shows "?a \<oplus> ?a = ?a"\<close>
    \<^verbatim>\<open>lemma fixes x :: nat abbrevs ?c = "x" shows "?a \<oplus> ?a = ?a"\<close>;
  val _ = Abbrevs_Test.like \<^theory>
    \<^verbatim>\<open>term "y \<oplus> z"\<close>
    \<^verbatim>\<open>lemma abbrevs ?a = "y \<oplus> z" shows True\<close>;
  val _ =
    (case Abbrevs_Test.warnings_of \<^theory>
      \<^verbatim>\<open>lemma fixes x :: nat abbrevs ?a = "x" shows "?a \<oplus> ?a = ?a" by (rule ae_left_nat_def)\<close> of
      [w] => Abbrevs_Test.check "20b: warning"
        (String.isSubstring "Fortunately, only one parse tree is well-formed" w)
    | ws => error ("20b: unexpected warnings\n" ^ cat_lines ws))
\<close>

lemma disambiguated_plain:
  fixes x :: nat
  abbrevs ?a = "x"
  shows "?a \<oplus> ?a = ?a"
  by (rule ae_left_nat_def)

lemma disambiguated:
  fixes x :: nat
  abbrevs ?a = "x"
  shows "(?a :: nat) \<oplus> ?a = ?a"
  by (rule ae_left_nat_def)

lemma disambiguated_explicit:
  fixes x :: nat
  shows "x \<oplus> x = x"
  by (rule ae_left_nat_def)

lemma two_types:
  abbrevs ?v = "0"
  shows "(?v \<oplus> (1::nat), ?v \<oplus> (1::int)) = (ae_left_nat 0 1, ae_left_int 0 1)"
  by (rule refl)

lemma two_types_explicit:
  "(0 \<oplus> (1::nat), 0 \<oplus> (1::int)) = (ae_left_nat 0 1, ae_left_int 0 1)"
  by (rule refl)

ML_val \<open>
  Abbrevs_Test.same "20b" @{thm disambiguated_plain} @{thm disambiguated_explicit};
  Abbrevs_Test.same "20b: annotated" @{thm disambiguated} @{thm disambiguated_explicit};
  Abbrevs_Test.same "20b: two types" @{thm two_types} @{thm two_types_explicit}
\<close>

context abbrevs ?a = "0::nat"
begin

lemma shadow_disambiguation:
  fixes x :: int
  abbrevs ?a = "x" and ?old = "?a"
  assumes h: "(?a :: int) \<oplus> ?a = ?a"
  shows "(?a :: int) \<oplus> ?a = ?a"
proof -
  have "?old = (0::nat)" by (rule refl)
  have "?a = x" by (rule refl)
  show ?thesis by (rule h)
qed

lemma shadow_plain:
  fixes x :: int
  abbrevs ?a = "x"
  shows "?a \<oplus> ?a = ?a"
  by (rule ae_left_int_def)

lemma shadow_old:
  fixes x :: int
  abbrevs ?a = "x" and ?old = "?a"
  shows "(?old :: nat) \<oplus> ?old = ?old"
  by (rule ae_left_nat_def)

lemma "?a = (0::nat)" by (rule refl)

end

lemma shadow_plain_explicit:
  fixes x :: int
  shows "x \<oplus> x = x"
  by (rule ae_left_int_def)

lemma shadow_old_explicit:
  "(0::nat) \<oplus> 0 = 0"
  by (rule ae_left_nat_def)

ML_val \<open>
  Abbrevs_Test.same "20b: shadow" @{thm shadow_plain} @{thm shadow_plain_explicit};
  Abbrevs_Test.same "20b: enclosing" @{thm shadow_old} @{thm shadow_old_explicit};
  (*A binding that a right-hand side mentions is of any type while the parser chooses.*)
  Abbrevs_Test.ambiguous \<^theory>
    \<^verbatim>\<open>context abbrevs ?a = "0::nat" begin
      lemma fixes x :: int abbrevs ?a = "x" and ?old = "?a"
        shows "?old \<oplus> ?old = ?old"\<close>
\<close>

locale ae_notation_source = fixes x :: nat abbrevs ?a = "x"
locale ae_notation_target = fixes y :: nat abbrevs ?b = "y"

locale ae_notation_import = ae_notation_source + assumes "?a \<oplus> ?a = ?a"
locale ae_notation_import_explicit = ae_notation_source + assumes "(x::nat) \<oplus> x = x"

locale ae_poly_notation = fixes p :: 'a abbrevs ?q = "p"

ML_val \<open>
  Abbrevs_Test.same_locale \<^theory>
    \<^locale>\<open>ae_notation_import\<close> \<^locale>\<open>ae_notation_import_explicit\<close>;
  (*The type that the expression gives a parameter is open while the parser chooses.*)
  Abbrevs_Test.ambiguous \<^theory>
    \<^verbatim>\<open>locale ae_poly_import = ae_poly_notation "1::nat" + assumes "?q \<oplus> ?q = ?q"\<close>
\<close>

context abbrevs ?a = "0::int"
begin

lemma obtain_annotated:
  fixes x :: nat
  abbrevs ?a = "x"
  obtains z where "z = (?a :: nat) \<oplus> ?a"
  by (rule that, rule refl)

lemma obtain_plain:
  fixes x :: nat
  abbrevs ?a = "x"
  obtains z where "z = ?a \<oplus> ?a"
  by (rule that, rule refl)

lemma obtain_annotated_explicit:
  fixes x :: nat
  obtains z where "z = x \<oplus> x"
  by (rule that, rule refl)

ML_val \<open>
  Abbrevs_Test.same "20b: obtains" @{thm obtain_annotated} @{thm obtain_annotated_explicit};
  Abbrevs_Test.same "20b: obtains plain" @{thm obtain_plain} @{thm obtain_annotated_explicit}
\<close>

interpretation ae_notation_source 1 + ae_notation_target "?a \<oplus> ?a" .
lemma "?b = ae_left_nat 1 1" by (rule refl)

end

lemma mixed_notation:
  abbrevs ?v = "0"
  obtains z where "z = ((?v::nat) \<oplus> (?v::nat), (?v::int))"
  by (rule that, rule refl)

lemma mixed_notation_explicit:
  obtains z where "z = ((0::nat) \<oplus> (0::nat), (0::int))"
  by (rule that, rule refl)

lemma mixed_shows:
  abbrevs ?v = "0"
  shows "((?v::nat) \<oplus> (?v::nat), (?v::int)) = (ae_left_nat 0 0, 0)"
  by (rule refl)

lemma mixed_shows_explicit:
  "((0::nat) \<oplus> (0::nat), (0::int)) = (ae_left_nat 0 0, 0)"
  by (rule refl)

ML_val \<open>
  Abbrevs_Test.same "mixed obtains" @{thm mixed_notation} @{thm mixed_notation_explicit};
  Abbrevs_Test.same "mixed shows" @{thm mixed_shows} @{thm mixed_shows_explicit}
\<close>

locale ae_poly_source = abbrevs ?v = "0"
locale ae_pair_target = fixes y :: "nat \<times> int" abbrevs ?pair = y
locale ae_mixed_import = ae_poly_source +
  ae_pair_target "((?v::nat) \<oplus> (?v::nat), (?v::int))"
begin
lemma "?pair = (ae_left_nat 0 0, 0::int)" by (rule refl)
end

no_notation ae_left_nat (infixl "\<oplus>" 65)
  and ae_left_int (infixl "\<oplus>" 65)

definition ae_xor :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  where "ae_xor a b = (a \<noteq> b)"

definition ae_union :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set"
  where "ae_union A B = A \<union> B"

notation ae_xor (infixl "\<oplus>" 65)
  and ae_union (infixl "\<oplus>" 65)

lemma xor_commute:
  abbrevs ?a = "True" and ?b = "False"
  shows "?a \<oplus> ?b = ?b \<oplus> ?a"
  by (simp add: ae_xor_def)

lemma xor_commute_explicit:
  "True \<oplus> False = False \<oplus> True"
  by (simp add: ae_xor_def)

ML_val \<open>
  Abbrevs_Test.same "20b: xor" @{thm xor_commute} @{thm xor_commute_explicit}
\<close>

no_notation ae_xor (infixl "\<oplus>" 65)
  and ae_union (infixl "\<oplus>" 65)

(*21*)
ML_val \<open>
  val warnings = Abbrevs_Test.warnings \<^theory>;
  val _ = warnings ["Introduced fixed type variable(s): 'a in \"xs\""]
    \<^verbatim>\<open>lemma True proof - let ?n = "length xs" show True by simp qed\<close>;
  val _ = warnings []
    \<^verbatim>\<open>lemma abbrevs ?n = "length xs"
      assumes "?n > 0" shows "?n > 0" by (rule assms)\<close>;
  val _ = warnings []
    \<^verbatim>\<open>lemma assumes "length xs > 0"
      shows "length xs > 0" by (rule assms)\<close>
\<close>

(*22, 23*)
lemma unused_zero:
  abbrevs ?z = "0"
  shows "x = x"
  by (rule refl)

lemma unused_zero_explicit: "x = x"
  by (rule refl)

lemma unused_typed:
  fixes x :: nat
  abbrevs ?y = "x + 1"
  shows "x = x"
  by (rule refl)

lemma unused_typed_explicit:
  fixes x :: nat
  shows "x = x"
  by (rule refl)

ML_val \<open>
  Abbrevs_Test.same "11" @{thm constrained} @{thm unused_typed_explicit};
  Abbrevs_Test.same "22" @{thm unused_zero} @{thm unused_zero_explicit};
  Abbrevs_Test.same "23" @{thm unused_typed} @{thm unused_typed_explicit}
\<close>

lemma distinct_rhs_types:
  abbrevs ?x = "a + a"
  abbrevs ?y = "b * b"
  shows True
proof -
  have "?x = ?x" by (rule refl)
  have "?y = ?y" by (rule refl)
  show True by simp
qed

lemma distinct_rhs_types_rev:
  abbrevs ?y = "b * b"
  abbrevs ?x = "a + a"
  shows True
proof -
  have "?x = ?x" by (rule refl)
  have "?y = ?y" by (rule refl)
  show True by simp
qed

lemma reserve_explicit:
  abbrevs ?u = "a + a"
  abbrevs ?w = "b::'a::times"
  shows True
proof -
  have "?u = ?u" by (rule refl)
  have "?w = ?w" by (rule refl)
  show True ..
qed

lemma reserve_explicit_rev:
  abbrevs ?w = "b::'a::times"
  abbrevs ?u = "a + a"
  shows True
proof -
  have "?u = ?u" by (rule refl)
  have "?w = ?w" by (rule refl)
  show True ..
qed

lemma retained_sort:
  abbrevs ?p = "a::'a::plus"
  abbrevs ?q = "b::'a"
  shows True
proof -
  have "?p = ?p" by (rule refl)
  have "?q = ?q" by (rule refl)
  show True ..
qed
ML_val \<open>
  Abbrevs_Test.like \<^theory>
    \<^verbatim>\<open>lemma True proof - let ?q = "b::'a" let ?p = "a::'a::plus"\<close>
    \<^verbatim>\<open>lemma abbrevs ?q = "b::'a" abbrevs ?p = "a::'a::plus" shows True\<close>
\<close>

lemma ae_before_attr[of "1::nat"]:
  fixes x :: 'a abbrevs ?k = "k = x" shows "x = x" by (rule refl)
lemma ae_before_attr_plain[of "1::nat"]:
  fixes x :: 'a shows "x = x" by (rule refl)
ML_val \<open>Abbrevs_Test.same "attribute export" @{thm ae_before_attr} @{thm ae_before_attr_plain}\<close>

context abbrevs ?f = "0"
begin
schematic_goal ae_sort_block: "(?z::?'a) = ?z" by (rule refl)
end
locale ae_sort_locale = abbrevs ?f = "0"
context ae_sort_locale
begin
schematic_goal ae_sort_reentry: "(?z::?'a) = ?z" by (rule refl)
end
schematic_goal ae_sort_plain: "(?z::?'a) = ?z" by (rule refl)
lemma "True = True" by (rule ae_sort_block)
lemma "True = True" by (rule ae_sort_locale.ae_sort_reentry)
ML_val \<open>
  Abbrevs_Test.same "scheme in context" @{thm ae_sort_block} @{thm ae_sort_plain};
  Abbrevs_Test.same "scheme on re-entry" @{thm ae_sort_locale.ae_sort_reentry} @{thm ae_sort_plain}
\<close>

(*23, 24, 25*)
ML_val \<open>
  val sort_error = Abbrevs_Test.like \<^theory>
    \<^verbatim>\<open>lemma fixes x shows "x = x" proof - let ?n = "x + 1"\<close>;
  val _ = sort_error
    \<^verbatim>\<open>lemma fixes x abbrevs ?y = "x + 1" shows "x = x"\<close>;
  val _ = sort_error
    \<^verbatim>\<open>lemma fixes x y abbrevs ?s = "x + y" shows True\<close>;
  val _ = Abbrevs_Test.unbound \<^theory> "l"
    \<^verbatim>\<open>lemma fixes x :: nat assumes "x = x" (is "?l = _")
      abbrevs ?b = "?l + 1" shows "?b = 2"\<close>
\<close>

(*26*)
lemma earlier_constant:
  abbrevs ?y = "id 1"
  fixes id :: "nat \<Rightarrow> nat"
  shows "?y = Fun.id (1::nat)"
  by (rule refl)

(*30*)
lemma finite_universe:
  fixes n :: nat
  abbrevs ?U = "UNIV :: 'a set"
  assumes "finite ?U"
  shows "finite (UNIV :: 'a set)"
proof -
  have "finite ?U" by (rule assms)
  then show ?thesis .
qed

lemma universe_card:
  fixes n :: nat
  abbrevs ?c = "card (UNIV :: 'a set)"
  assumes "?c = n"
  shows "card (UNIV :: 'a set) = n"
proof -
  have "?c = n" by (rule assms)
  then show ?thesis .
qed

(*31*)
lemma free_sum:
  abbrevs ?s = "a + b"
  assumes h: "?s = 1"
  shows "?s = (1::nat)"
proof -
  have "?s = a + b" by (rule refl)
  have eq: "?s = 1" by (rule h)
  show ?thesis by (rule eq)
qed


section \<open>Context blocks\<close>

(*32*)
context
  fixes x :: nat
  abbrevs ?y = "x + 1" and ?z = "0"
begin

lemma block_successor: "?y = x + 1" by (rule refl)

definition block_value where "block_value = ?y"

lemma "block_value = x + 1" by (rule block_value_def)

context
begin

lemma "?y = x + 1" by (rule refl)

end

lemma "?z = (0::nat) \<and> ?z = (0::int)" by (intro conjI refl)

definition block_zero where "block_zero = (?z::int)"

lemma "block_zero = (0::int)" by (rule block_zero_def)

end

ML_val \<open>
  Abbrevs_Test.unbound \<^theory> "y" \<^verbatim>\<open>term "?y"\<close>;
  Abbrevs_Test.unbound \<^theory> "z" \<^verbatim>\<open>term "?z"\<close>
\<close>

context
  fixes k :: nat
  abbrevs ?a = "k"
begin

lemma block_shadow:
  fixes x :: nat
  abbrevs ?a = "x" and ?b = "?a"
  shows "?b = k"
proof -
  have "?a = x" by (rule refl)
  have "?b = k" by (rule refl)
  show ?thesis by (rule refl)
qed

lemma "?a = k" by (rule refl)

end

(*33: the assumption, but not the abbreviation, closes over P.*)
context
  fixes x :: nat
  abbrevs ?y = "x + 1"
  assumes block_predicate: "P ?y"
begin

lemma "Q (x + 1)" by (rule block_predicate)

end

context
  fixes x :: nat
  assumes explicit_predicate: "P (x + 1)"
begin

lemma "Q (x + 1)" by (rule explicit_predicate)

end

(*33a*)
context
  fixes a b :: "'a::plus"
  abbrevs ?s = "a + b"
begin

lemma exported_sum: "?s = a + b" by (rule refl)

definition block_identity where "block_identity c = c"

end

lemma exported_sum_explicit:
  fixes a b :: "'a::plus"
  shows "a + b = a + b"
  by (rule refl)

ML_val \<open>
  Abbrevs_Test.same "33a" @{thm exported_sum} @{thm exported_sum_explicit};
  val T = Sign.the_const_type \<^theory> \<^const_name>\<open>block_identity\<close>;
  val _ = Abbrevs_Test.check "33a: polymorphic identity"
    (is_TVar (domain_type T) andalso domain_type T = range_type T)
\<close>

(*33b, 33c: one message, first occurrence order, no duplicates.*)
ML_val \<open>
  val singular = Abbrevs_Test.exact \<^theory> "Extra variable on rhs: \"j\"";
  val plural = Abbrevs_Test.exact \<^theory> "Extra variables on rhs: \"a\", \"b\"";
  val _ = singular
    \<^verbatim>\<open>context abbrevs ?s = "j + j" and ?u = "j" begin\<close>;
  val _ = plural
    \<^verbatim>\<open>context abbrevs ?s = "a + b" begin\<close>;
  val _ = plural
    \<^verbatim>\<open>context abbrevs ?s = "a + b" assumes "?s = (1::nat)" begin\<close>;
  val _ = plural
    \<^verbatim>\<open>context abbrevs ?s = "a + a" and ?u = "b + a" begin\<close>;
  val _ = Abbrevs_Test.exact \<^theory> "Extra variables on rhs: \"b\", \"a\""
    \<^verbatim>\<open>context abbrevs ?s = "b + b" and ?u = "a + b" begin\<close>;
  val _ = singular
    \<^verbatim>\<open>context fixes k :: nat begin context abbrevs ?s = "k + j" begin\<close>;
  val _ = Abbrevs_Test.exact \<^theory> "Extra variables on rhs: \"b\", \"c\""
    \<^verbatim>\<open>context fixes a :: nat abbrevs ?s = "a + b" and ?u = "c * a" begin\<close>
\<close>

context
  assumes written_sum: "a + b = (1::nat)"
begin

lemma "x + y = (1::nat)" by (rule written_sum)

end

(*33d*)
context fixes k :: nat
begin

context abbrevs ?a = "k + 1"
begin

lemma "?a = k + 1" by (rule refl)

end

end

context
  abbrevs ?y = "x + 1"
  fixes x :: nat
begin

lemma "?y = x + 1" by (rule refl)

end

locale fixed_parent = fixes x :: nat

locale inherited_fix = fixed_parent +
  abbrevs ?y = "x + 1"
begin

lemma "?y = x + 1" by (rule refl)

end

locale renamed_fix = fixed_parent k for k :: nat +
  abbrevs ?y = "k + 1"
begin

lemma "?y = k + 1" by (rule refl)

end

(*33e*)
ML_val \<open>
  val reject = Abbrevs_Test.exact \<^theory> "Extra variable on rhs: \"j\"";
  val _ = reject
    \<^verbatim>\<open>locale bad_free = fixes x :: nat abbrevs ?s = "x + j"\<close>;
  val _ = reject
    \<^verbatim>\<open>experiment fixes x :: nat abbrevs ?s = "x + j" begin\<close>;
  val _ = reject
    \<^verbatim>\<open>class bad_free = fixes ae_op :: "'a \<Rightarrow> 'a"
      abbrevs ?s = "ae_op j"\<close>
\<close>

(*34*)
context
  abbrevs ?U = "UNIV :: 'a set"
  assumes fin: "finite ?U"
begin

lemma "finite ?U" by (rule fin)

end


section \<open>Locale bindings\<close>

(*35*)
locale ae_parent =
  fixes x :: nat
  abbrevs ?y = "x + 1"
  assumes step: "x < ?y"
begin

lemma original: "?y = x + 1" by (rule refl)

lemma shadow_nat:
  abbrevs ?y = "x + 2"
  shows "?y = x + 2"
proof -
  have "?y = x + 2" by (rule refl)
  show ?thesis by (rule refl)
qed

lemma restored_nat: "?y = x + 1" by (rule refl)

lemma shadow_bool:
  abbrevs ?y = "True"
  shows "?y = True"
proof -
  have "?y = True" by (rule refl)
  show ?thesis by (rule refl)
qed

lemma restored_bool: "?y = x + 1" by (rule refl)

lemma shadow_outer_rhs:
  assumes old: "?y = x + 1"
  abbrevs ?y = "Suc ?y"
  shows "?y = Suc (x + 1)"
proof -
  have "x + 1 = x + 1" by (rule old)
  have "?y = Suc (x + 1)" by (rule refl)
  show ?thesis by (rule refl)
qed

lemma restored_rhs: "?y = x + 1" by (rule refl)

lemma shadow_simultaneous:
  abbrevs ?y = "True" and ?old = "?y"
  shows "?y = True \<and> ?old = x + 1"
proof -
  have "?y = True" by (rule refl)
  have "?old = x + 1" by (rule refl)
  show ?thesis by (intro conjI refl)
qed

lemma restored_simultaneous: "?y = x + 1" by (rule refl)

end

locale ae_parent_explicit =
  fixes x :: nat
  assumes step: "x < x + 1"

ML_val \<open>
  Abbrevs_Test.same_locale \<^theory>
    \<^locale>\<open>ae_parent\<close> \<^locale>\<open>ae_parent_explicit\<close>;
  Abbrevs_Test.unbound \<^theory> "y" \<^verbatim>\<open>term "?y"\<close>
\<close>

context ae_parent
begin

lemma reentered: "?y = x + 1" by (rule refl)

context abbrevs ?next = "Suc x"
begin

lemma "?next = Suc x" by (rule refl)

end

lemma after_nested: "?y = x + 1" by (rule refl)

end

(*36: use the inherited declaration in the new header, then replace it.*)
locale ae_child = ae_parent +
  abbrevs ?old = "?y"
  assumes inherited: "?old = x + 1"
  abbrevs ?y = "Suc ?old"
begin

lemma inherited_binding: "?old = x + 1" by (rule refl)
lemma overridden_binding: "?y = Suc (x + 1)" by (rule refl)

end

context ae_child
begin

lemma "?old = x + 1 \<and> ?y = Suc (x + 1)" by (intro conjI refl)

end

context ae_parent
begin

lemma unchanged_parent: "?y = x + 1" by (rule refl)

end

locale ae_interpret =
  fixes x :: nat
  abbrevs ?y = "x + 1" and ?z = "0"

context ae_interpret
begin

lemma "?z = (0::nat) \<and> ?z = (0::int)" by (intro conjI refl)

end

lemma proof_interpretation: True
proof -
  let ?y = "False"
  interpret p: ae_interpret "3::nat" .
  have "?y = (3::nat) + 1" by (rule refl)
  show True by (rule TrueI)
qed

ML_val \<open>
  Abbrevs_Test.unbound \<^theory> "y" \<^verbatim>\<open>term "?y"\<close>
\<close>

context
begin

interpretation c: ae_interpret "7::nat" .

lemma "?y = (7::nat) + 1" by (rule refl)

end

ML_val \<open>
  Abbrevs_Test.unbound \<^theory> "y" \<^verbatim>\<open>term "?y"\<close>
\<close>

interpretation g: ae_interpret "5::nat" .

ML_val \<open>
  Abbrevs_Test.unbound \<^theory> "y" \<^verbatim>\<open>term "?y"\<close>;
  Abbrevs_Test.unbound \<^theory> "z" \<^verbatim>\<open>term "?z"\<close>
\<close>

(*An imported abbreviation must not fix the type of an implicit parameter.*)
locale ae_generic = fixes x :: 'a abbrevs ?p = "x"

locale ae_specialized = ae_generic + assumes h: "x = (0::nat)"
begin
lemma "?p = (0::nat)" by (rule h)
end

locale ae_specialized_use = ae_generic + assumes h: "?p = (0::nat)"
begin
lemma "x = (0::nat)" by (rule h)
end

locale ae_specialized_rhs = ae_generic +
  abbrevs ?q = "?p"
  assumes h: "?q = (0::nat)"
begin
lemma "?q = x" by (rule refl)
lemma "?p = (0::nat)" by (rule h)
end

locale ae_type_only = fixes x :: 'a abbrevs ?U = "UNIV :: 'a set" and ?z = "0"

locale ae_set_specialized = ae_type_only +
  assumes h: "?U = (UNIV :: nat set)"
    and multi: "?z = (0::nat) \<and> ?z = (0::int)"
begin
lemma "x = (x::nat)" by (rule refl)
lemma "?U = (UNIV :: nat set)" by (rule refl)
end

locale ae_unused_alias = ae_type_only +
  abbrevs ?V = "?U"
  assumes h: "x = (0::int)"
begin
ML_val \<open>
  Abbrevs_Test.check "36: unused alias"
    (fastype_of (Syntax.read_term \<^context> "?V") = \<^typ>\<open>int set\<close>)
\<close>
lemma "?V = (UNIV :: int set)" by (rule refl)
end

(*A subsequent instance can constrain the type of an earlier one.*)
locale ae_nat_param = fixes y :: nat
locale ae_follow = ae_generic + ae_nat_param "?p"
begin
lemma "?p = (x::nat)" by (rule refl)
end

context
begin
interpretation ae_generic x + ae_nat_param x for x .
end

locale ae_hidden = abbrevs ?n = "card (UNIV :: 'b set)"
locale ae_hidden_use = ae_hidden +
  assumes h: "?n TYPE(nat) = card (UNIV :: nat set)"
begin
lemma "?n TYPE(nat) = card (UNIV :: nat set)" by (rule h)
end

(*A type free not present in any parameter is not an instance parameter.*)
locale ae_extra = abbrevs ?U = "UNIV :: 'a set" assumes "finite ?U"

ML_val \<open>
  Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>locale ae_explicit = ae_extra + assumes "(UNIV :: 'a set) = (UNIV :: nat set)"\<close>;
  Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>locale ae_inconsistent = ae_extra + assumes "?U = (UNIV :: nat set)"\<close>
\<close>

locale ae_number = fixes i :: nat abbrevs ?c = "i"
locale ae_card = ae_number "card UNIV" +
  assumes h: "?c = 0" and same: "?c = ?c"
begin
lemma "?c = 0" by (rule h)
lemma "?c = ?c" by (rule same)
end

locale ae_drop = fixes f :: "nat \<Rightarrow> nat" abbrevs ?p = "f (length [])"
locale ae_drop_middle = ae_drop "\<lambda>_. 0"
locale ae_drop_direct = ae_drop "\<lambda>_. 0" + assumes h: "?p = (0::nat)"
begin
lemma "?p = (0::nat)" by (rule refl)
end
locale ae_drop_indirect = ae_drop_middle + assumes h: "?p = (0::nat)"
begin
lemma "?p = (0::nat)" by (rule refl)
end
locale ae_keep = ae_drop "\<lambda>x. x" + assumes h: "?p TYPE(nat) = length ([]::nat list)"
begin
lemma "?p TYPE(nat) = length ([]::nat list)" by (rule refl)
end

locale ae_first = abbrevs ?flag = True
locale ae_second = abbrevs ?flag = False
locale ae_before = ae_first + ae_second + abbrevs ?copy = "?flag" assumes h: "?flag"
interpretation ae_second .
locale ae_after = ae_first + ae_second + ae_first + abbrevs ?copy = "?flag" assumes h: "?flag"
begin
lemma "?flag = False" by (rule refl)
lemma "?copy = False" by (rule refl)
lemma False by (rule h)
end
context ae_after
begin
lemma "?flag = False" by (rule refl)
lemma "?copy = False" by (rule refl)
end
ML_val \<open>
  Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_before\<close> \<^locale>\<open>ae_after\<close>
\<close>

locale ae_other = fixes j :: nat abbrevs ?p = "j"
locale ae_duplicate = a: ae_generic x + ae_other 2 + b: ae_generic "x::nat" for x +
  abbrevs ?r = "?p" assumes h: "?p = 2"
begin
lemma "?p = (2::nat)" by (rule refl)
lemma "?r = (2::nat)" by (rule refl)
lemma "(2::nat) = 2" by (rule h)
end
context ae_duplicate
begin
lemma "?p = ?r" by (rule refl)
end

locale ae_duplicate_explicit = a: ae_generic x + ae_other 2 + b: ae_generic x for x :: nat +
  assumes h: "(2::nat) = 2"
locale ae_branch = ae_generic
locale ae_diamond = a: ae_generic x + ae_other 2 + b: ae_branch "x::nat" for x +
  assumes h: "?p = 2"
begin
lemma "?p = (2::nat)" by (rule refl)
end
ML_val \<open>
  Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_duplicate\<close>
    \<^locale>\<open>ae_duplicate_explicit\<close>;
  Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_diamond\<close>
    \<^locale>\<open>ae_duplicate_explicit\<close>
\<close>

locale ae_distinct = a: ae_generic x + ae_other 2 + b: ae_generic "Suc x" for x +
  assumes h: "?p = 2"
begin
lemma "?p = Suc x" by (rule refl)
lemma "Suc x = 2" by (rule h)
end

locale ae_last = fixes k :: nat abbrevs ?r = "k"
locale ae_sets = fixes S :: "nat set"

context
begin
interpretation ae_generic "1::nat" + ae_other "id (2::nat)"
  rewrites "id (2::nat) = 2" + ae_last "?p" by simp
lemma "?p = (2::nat)" by (rule refl)
lemma "?r = (2::nat)" by (rule refl)
end

context abbrevs ?p = "3::nat"
begin
interpretation ae_generic "1::nat" + ae_last 2
  rewrites ae_outer_eq: "?p + 0 = ?p" by simp
lemma "(1::nat) + 0 = 1" by (rule ae_outer_eq)
end

context
begin
interpretation ae_generic "1::nat" + ae_last 2
  rewrites ae_prior_eq: "?p + 0 = ?p" by simp
lemma "(1::nat) + 0 = 1" by (rule ae_prior_eq)
end

context
begin
interpretation ae_generic "1::nat" + ae_other 2
  rewrites ae_current_eq: "?p + 0 = ?p" by simp
lemma "(2::nat) + 0 = 2" by (rule ae_current_eq)
end

context
begin
interpretation ae_generic x rewrites "id True = True" + ae_nat_param x for x by simp
interpretation ae_type_only x rewrites "id True = True" + ae_sets "?U" for x by simp
end

(*A raw argument may have constraints even if normalization drops it.*)
locale ae_bool = fixes k :: bool
locale ae_dropped = ae_bool "(\<lambda>_. True) (x::nat)" + ae_first for x + assumes h: "x = x"
locale ae_dropped_plain = ae_bool "(\<lambda>_. True) (x::nat)" for x + assumes h: "x = x"
ML_val \<open>
  Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_dropped\<close> \<^locale>\<open>ae_dropped_plain\<close>;
  val compare = Abbrevs_Test.like \<^theory>;
  val _ = compare
    \<^verbatim>\<open>locale bad = ae_bool "(\<lambda>_. True) (x::nat)" for x + assumes "x = (0::int)"\<close>
    \<^verbatim>\<open>locale bad = ae_bool "(\<lambda>_. True) (x::nat)" + ae_first for x + assumes "x = (0::int)"\<close>;
  val _ = compare
    \<^verbatim>\<open>locale bad = ae_bool "(\<lambda>_. True) (x::nat)"\<close>
    \<^verbatim>\<open>locale bad = ae_bool "(\<lambda>_. True) (x::nat)" + ae_first\<close>;
  val _ = compare
    \<^verbatim>\<open>locale bad = ae_bool "(\<lambda>_. True) (x::nat)" + ae_bool x for x\<close>
    \<^verbatim>\<open>locale bad = ae_bool "(\<lambda>_. True) (x::nat)" + ae_first + ae_bool x for x\<close>
\<close>

locale ae_rigid = fixes x :: 'b abbrevs ?U = "UNIV :: 'a set" assumes fin: "finite ?U"
locale ae_rigid_via = ae_rigid x for x :: 'b
locale ae_renamed = fixes x :: 'b abbrevs ?U = "UNIV :: 'z set" assumes fin: "finite ?U"
ML_val \<open>
  val reject = Abbrevs_Test.type_error \<^theory>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_rigid + assumes "(UNIV :: 'a set) = (UNIV :: nat set)"\<close>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_rigid + assumes "?U = (UNIV :: nat set)"\<close>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_rigid_via + assumes "?U = (UNIV :: nat set)"\<close>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_renamed + assumes "(UNIV :: 'z set) = (UNIV :: nat set)"\<close>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_renamed + assumes "?U = (UNIV :: nat set)"\<close>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_rigid + ae_sets "UNIV :: 'a set"\<close>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_rigid + ae_sets "?U"\<close>
\<close>

locale ae_rigid_child = ae_rigid + assumes keep: "finite ?U" and n: "x = (0::nat)"
context ae_rigid_child
begin
lemma "finite (UNIV :: 'a set)" by (rule keep)
lemma "finite ?U" by (rule fin)
end

locale ae_unsorted = fixes k :: "'a::{}" abbrevs ?k = k
locale ae_prop = fixes P :: "prop"
locale ae_prop_alias = ae_unsorted + ae_prop "?k"
locale ae_prop_direct = ae_unsorted + assumes h: "PROP k"
locale ae_prop_used = ae_unsorted + assumes h: "PROP ?k"
interpretation ae_unsorted k + ae_prop k for k .
locale ae_infer_ord = ae_generic "x::'t" for x + assumes h: "(?p::'t::ord) = x"
locale ae_infer_plain = fixes x :: "'t::ord" assumes h: "x = x"
locale ae_infer_later = ae_generic "x::'t" + ae_generic "y::'t::ord" for x y
ML_val \<open>
  Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_infer_ord\<close> \<^locale>\<open>ae_infer_plain\<close>;
  Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_prop_used\<close> \<^locale>\<open>ae_prop_direct\<close>;
  Abbrevs_Test.like \<^theory>
    \<^verbatim>\<open>locale bad = ae_generic "x::'t::type" for x + assumes "(x::'t::ord) = x"\<close>
    \<^verbatim>\<open>locale bad = ae_generic "x::'t::type" for x + assumes "(?p::'t::ord) = x"\<close>
\<close>

locale ae_notes = abbrevs ?u = True
locale ae_notes_before = ae_notes + notes h = refl[of "?u"]
interpretation ae_notes .
locale ae_notes_compete = abbrevs ?u = False
locale ae_notes_after = ae_notes_compete + ae_notes +
  notes h = refl[of "?u"]
  abbrevs ?u = False
  notes h' = refl[of "?u"]
begin
lemma "True = True" by (rule h)
lemma "False = False" by (rule h')
end
ML_val \<open>Abbrevs_Test.unbound \<^theory> "u" \<^verbatim>\<open>term "?u"\<close>\<close>

context
begin
interpretation a: ae_generic x + ae_other 2 + b: ae_generic "x::nat"
  rewrites ae_dup_eq: "?p + 0 = ?p" for x by simp
lemma "(2::nat) + 0 = 2" by (rule ae_dup_eq)
end

locale ae_rw_src = fixes x :: 'a abbrevs ?p = "id x"
context
begin
interpretation ae_rw_src x rewrites ae_rr: "?p = x" +
  ae_nat_param x rewrites ae_ss: "id ?p = ?p" + ae_last "?p" for x by simp_all
lemma "?p = ?r" by (rule refl)
lemma "id (x::nat) = x" by (rule ae_ss)
end

(*Redundancy established only by the assumption does not revisit its expansion.*)
locale ae_late = a: ae_generic "0::nat" + ae_other 2 + b: ae_generic 0 +
  abbrevs ?saved = "?p" assumes h: "?p = (2::nat)"
begin
lemma "(0::nat) = 2" by (rule h)
lemma "?p = (2::nat)" by (rule refl)
lemma "?saved = (2::nat)" by (rule refl)
end

locale ae_exported = fixes x :: nat abbrevs ?u = x
locale ae_sub = fixes k :: nat
sublocale ae_sub < ae_exported "Suc a" for a .
locale ae_sub_use = ae_sub + ae_last "?u 3" + assumes h: "?u 4 = Suc 4"
begin
lemma "?r = Suc 3" by (rule refl)
lemma "?u 4 = Suc 4" by (rule h)
end
locale ae_drop_var = fixes f :: "nat \<Rightarrow> nat"
sublocale ae_drop_var < ae_exported "f a" for a .
context abbrevs ?a = True
begin
interpretation ae_drop_var "\<lambda>_. 0" + ae_last "?u" .
lemma "?r = (0::nat)" by (rule refl)
end
ML_val \<open>
  val _ = Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>context abbrevs ?a = "7::nat" begin interpretation ae_sub 0 + ae_last "Suc"\<close>;
  val _ = Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>context abbrevs ?a = "7::nat" begin interpretation ae_sub 0 + ae_last "?u"\<close>
\<close>

locale ae_bool_bind = fixes k :: bool abbrevs ?c = k
ML_val \<open>
  val bad = Abbrevs_Test.like \<^theory> \<^verbatim>\<open>locale bad = ae_bool "u = u"\<close>;
  val _ = bad \<^verbatim>\<open>locale bad = ae_bool_bind "u = u"\<close>;
  val _ = bad \<^verbatim>\<open>locale bad = ae_bool_bind "u = u" + ae_bool "?c"\<close>
\<close>
locale ae_bool_fixed = ae_bool_bind "u = u" for u :: nat

locale ae_natl = fixes y :: "nat list" abbrevs ?r = y
context
begin
interpretation ae_rw_src "[w]" rewrites ae_list_eq: "?p = [w]" + ae_natl "?p" for w by simp
lemma "?p = ?r" by (rule refl)
lemma "?r = (\<lambda>w::nat. [w])" by (rule refl)
end
context
begin
interpretation ae_rw_src "[]" rewrites ae_nil_eq: "?p = []" + ae_natl "?p" by simp
lemma "?r = ([] :: nat list)" by (rule refl)
end
locale ae_rigid_rw = fixes x :: 'b abbrevs ?p = "id (UNIV :: 'a set)"
  assumes h: "(UNIV :: 'a set) = UNIV"
ML_val \<open>
  Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>interpretation ae_rigid_rw x rewrites "?p = UNIV" + ae_sets "UNIV :: 'a set" for x\<close>;
  Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>interpretation ae_rigid_rw x rewrites "?p = UNIV" + ae_sets "?p" for x\<close>
\<close>

locale ae_two_zeros = fixes x :: "'a::zero"
  abbrevs ?a = "id (0::'a)" and ?b = "id (0::int)"
locale ae_int_obs = fixes s :: int abbrevs ?seen = s
context
begin
interpretation ae_two_zeros x rewrites ae_nat_zero: "?a = (if x = x then 0 else 0)" +
  ae_nat_param x + ae_int_obs "?b" for x :: nat by simp
lemma "?seen = id (0::int)" by (rule refl)
end

locale ae_any = fixes x :: "'a::{}" abbrevs ?flag = True
locale ae_bool_obs = fixes z :: bool abbrevs ?seen = z
interpretation ae_any k for k :: 'a .
context abbrevs ?flag = False
begin
interpretation ae_any k + ae_prop k rewrites ae_flag_eq: "id ?flag = ?flag" +
  ae_bool_obs "?flag" for k by simp
lemma "id True = True" by (rule ae_flag_eq)
lemma "?seen = True" by (rule refl)
end

(*37, 38*)
ML_val \<open>
  Abbrevs_Test.like \<^theory> \<^verbatim>\<open>term "Suc True"\<close>
    \<^verbatim>\<open>locale bad_term = fixes x :: nat abbrevs ?y = "Suc True"\<close>;
  Abbrevs_Test.warnings \<^theory> []
    \<^verbatim>\<open>locale warning_locale = fixes f :: "'a \<Rightarrow> nat"
      abbrevs ?z = "0" assumes "f x = ?z"\<close>
\<close>

locale ae_function =
  fixes f :: "'a \<Rightarrow> nat"
  abbrevs ?z = "0"
  assumes "f x = ?z"

locale ae_function_explicit =
  fixes f :: "'a \<Rightarrow> nat"
  assumes "f x = 0"

ML_val \<open>
  Abbrevs_Test.same_locale \<^theory>
    \<^locale>\<open>ae_function\<close> \<^locale>\<open>ae_function_explicit\<close>
\<close>


section \<open>Classes and experiments\<close>

(*39a, 39b, 39c*)
ML_val \<open>
  val _ = Abbrevs_Test.exact \<^theory>
    "No type variable other than 'a allowed in class specification"
    \<^verbatim>\<open>class bad_type_variable = fixes ae_f :: "'a \<Rightarrow> 'a"
      abbrevs ?i = "id :: 'b \<Rightarrow> 'b"\<close>;
  val reject = Abbrevs_Test.exact \<^theory>
    "Sort constraint zero inconsistent with default type for type variable \"'a\"";
  val _ = reject
    \<^verbatim>\<open>class bad_zero = fixes ae_f :: "'a \<Rightarrow> nat"
      abbrevs ?z = "0" assumes "ae_f x = ?z"\<close>;
  val _ = reject
    \<^verbatim>\<open>class bad_unused_zero = fixes ae_e
      abbrevs ?z = "0" assumes "ae_e = ae_e" and "?z = (0::nat)"\<close>
\<close>

class ae_zero = zero +
  fixes ae_result :: "'a \<Rightarrow> nat"
  abbrevs ?z = "0"
  assumes "ae_result x = ?z"

class ae_zero_explicit = zero +
  fixes ae_result :: "'a \<Rightarrow> nat"
  assumes "ae_result x = 0"

ML_val \<open>
  Abbrevs_Test.same_class \<^theory>
    \<^class>\<open>ae_zero\<close> \<^class>\<open>ae_zero_explicit\<close>
\<close>

(*Each class assumption must mention the class type parameter.*)
class ae_typed_zero =
  fixes ae_element
  abbrevs ?z = "0::nat"
  assumes "ae_element = ae_element \<and> ?z = (0::nat)"

class ae_typed_zero_explicit =
  fixes ae_element
  assumes "ae_element = ae_element \<and> 0 = (0::nat)"

ML_val \<open>
  Abbrevs_Test.same_class \<^theory>
    \<^class>\<open>ae_typed_zero\<close> \<^class>\<open>ae_typed_zero_explicit\<close>
\<close>

(*39d, 39e*)
class ae_operation =
  fixes ae_apply :: "'a \<Rightarrow> 'a"
  abbrevs ?n = "(0::nat)"
  abbrevs ?i = "id"
  abbrevs ?op = "ae_apply"
begin

lemma operation_binding: "?op x = ae_apply x" by (rule refl)
lemma operation_number: "?n = (0::nat)" by (rule refl)
lemma operation_identity: "?i (ae_apply x) = id (ae_apply x)" by (rule refl)

end

context ae_operation
begin

lemma operation_reentered: "?op x = ae_apply x" by (rule refl)

end

class ae_suboperation = ae_operation +
  abbrevs ?twice = "\<lambda>x. ae_apply (ae_apply x)"
begin

lemma inherited_operation: "?op x = ae_apply x" by (rule refl)
lemma subclass_operation: "?twice x = ae_apply (ae_apply x)" by (rule refl)

end

ML_val \<open>
  Abbrevs_Test.unbound \<^theory> "op" \<^verbatim>\<open>term "?op"\<close>
\<close>

(*A syntactic binding must not introduce an extra sort hypothesis.*)
lemma ae_plain_true: True by (rule TrueI)
lemma ae_unused_op: abbrevs ?f = "ae_apply" shows True by (rule TrueI)
lemma ae_used_op: abbrevs ?f = "ae_apply" shows "?f = ?f" by (rule refl)
lemma ae_written_op: "ae_apply = ae_apply" by (rule refl)
lemma True by (rule ae_unused_op)

locale ae_unused_locale = abbrevs ?f = "ae_apply"
context ae_unused_locale
begin
lemma ae_reentered_true: True by (rule TrueI)
end
lemma True by (rule ae_unused_locale.ae_reentered_true)

ML_val \<open>
  fun same_sorts th th' = Abbrevs_Test.check "extra sorts"
    (Thm.extra_shyps th = Thm.extra_shyps th');
  val _ = same_sorts @{thm ae_plain_true} @{thm ae_unused_op};
  val _ = same_sorts @{thm ae_plain_true} @{thm ae_unused_locale.ae_reentered_true};
  val _ = same_sorts @{thm ae_used_op} @{thm ae_written_op}
\<close>

ML_val \<open>
  val reject = Abbrevs_Test.exact \<^theory>
    "Sort constraint {} inconsistent with default ord for type variable \"'a\"";
  val _ = reject \<^verbatim>\<open>class ae_missing = fixes ee :: "'a::ord" and ff\<close>;
  val _ = reject \<^verbatim>\<open>class ae_missing = fixes ee :: "'a::ord" and ff abbrevs ?i = id\<close>
\<close>

class ae_both_typed = fixes ae_ee :: "'a::ord" and ae_ff :: 'a

class ae_ordered =
  fixes ae_ord_f :: "'a::ord \<Rightarrow> 'a"
  abbrevs ?i = "id"
begin
lemma "?i (ae_ord_f x) = id (ae_ord_f x)" by (rule refl)
end

class ae_ordered_plain = fixes ae_ord_f :: "'a::ord \<Rightarrow> 'a"

ML_val \<open>
  Abbrevs_Test.same_class \<^theory>
    \<^class>\<open>ae_ordered\<close> \<^class>\<open>ae_ordered_plain\<close>
\<close>

class ae_empty =
  abbrevs ?c = "card (UNIV :: 'a set)" and ?U = "UNIV :: 'a set"
begin
lemma "?c = card (UNIV :: 'a set)" by (rule refl)
end

context ae_empty
begin
lemma "?c = card (UNIV :: 'a set)" by (rule refl)
end

class ae_finite = finite +
  abbrevs ?c = "card (UNIV :: 'a set)" and ?U = "UNIV :: 'a set"
begin
lemma "?c = card (UNIV :: 'a set)" by (rule refl)
end

context ae_finite
begin
lemma "?c = card (UNIV :: 'a set)" by (rule refl)
end

ML_val \<open>
  Abbrevs_Test.like \<^theory>
    \<^verbatim>\<open>context fixes S :: "'a set" abbrevs ?U = "UNIV :: 'a set" begin
      term "?U = (UNIV :: nat set)"\<close>
    \<^verbatim>\<open>context ae_finite begin term "?U = (UNIV :: nat set)"\<close>
\<close>

class ae_stronger = ae_empty +
  fixes ae_hf :: "'a::ord"
  abbrevs ?i = id and ?alias = "?U"
  assumes mem: "ae_hf \<in> ?U"
begin
lemma "ae_hf = ae_hf" by (rule refl)
lemma "?i ae_hf = id ae_hf" by (rule refl)
lemma "insert ae_hf ?U = insert ae_hf ?alias" by (rule refl)
end

context ae_stronger
begin
lemma "ae_hf = ae_hf" by (rule refl)
lemma "?i ae_hf = id ae_hf" by (rule refl)
lemma "insert ae_hf ?U = insert ae_hf ?alias" by (rule refl)
end

class ae_stronger_explicit = ae_empty +
  fixes ae_hf :: "'a::ord"
  assumes mem: "ae_hf \<in> UNIV"

ML_val \<open>
  val _ = Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>class ae_bad = ae_empty + fixes xs :: "'a list" assumes mem: "xs \<in> (UNIV::'a set)"\<close>;
  val _ = Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>class ae_bad = ae_empty + fixes xs :: "'a list" assumes mem: "xs \<in> ?U"\<close>;
  val _ = Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>class ae_bad = ae_empty + fixes x :: 'a assumes mem: "x=x \<and> (0::nat) \<in> (UNIV::'a set)"\<close>;
  val _ = Abbrevs_Test.type_error \<^theory>
    \<^verbatim>\<open>class ae_bad = ae_empty + fixes x :: 'a assumes mem: "x=x \<and> (0::nat) \<in> ?U"\<close>
\<close>

class ae_proved = fixes ae_late_el :: "'a::ord"
begin
subclass ae_empty .
end
context ae_proved
begin
lemma "insert ae_late_el ?U = insert ae_late_el UNIV" by (rule refl)
end
class ae_descendant = ae_proved + assumes mem: "insert ae_late_el ?U = ?U"
begin
lemma "insert ae_late_el ?U = insert ae_late_el UNIV" by (rule refl)
end

class ae_carrier = fixes ae_el0 :: 'a
class ae_constrained = ae_carrier + constrains ae_el0 :: "'a::ord" abbrevs ?i = id
begin
lemma "?i ae_el0 = id ae_el0" by (rule refl)
end
context ae_constrained
begin
lemma "?i ae_el0 = id ae_el0" by (rule refl)
end
class ae_constrained_plain = ae_carrier + constrains ae_el0 :: "'a::ord"

ML_val \<open>
  Abbrevs_Test.same_class \<^theory>
    \<^class>\<open>ae_stronger\<close> \<^class>\<open>ae_stronger_explicit\<close>;
  Abbrevs_Test.same_class \<^theory>
    \<^class>\<open>ae_constrained\<close> \<^class>\<open>ae_constrained_plain\<close>;
  Abbrevs_Test.like \<^theory>
    \<^verbatim>\<open>class ae_bad_op = ae_carrier + abbrevs ?i = "(<)"\<close>
    \<^verbatim>\<open>class ae_bad_op = ae_carrier + constrains ae_el0 :: "'a::ord" abbrevs ?i = "(<)"\<close>
\<close>

class ae_flag = abbrevs ?flag = True
class ae_flag_child = ae_flag + fixes ae_el :: 'a abbrevs ?saved = "?flag"
begin
lemma "?saved = True" by (rule refl)
end

ML_val \<open>
  Abbrevs_Test.like \<^theory> \<^verbatim>\<open>term "ae_apply :: nat \<Rightarrow> nat"\<close>
    \<^verbatim>\<open>class ae_invalid = ae_operation + abbrevs ?t = "ae_apply (0::nat)"\<close>
\<close>

instantiation nat :: ae_operation
begin
definition ae_apply_nat :: "nat \<Rightarrow> nat" where "ae_apply_nat n = n"
instance ..
end

class ae_concrete = ae_operation + abbrevs ?t = "ae_apply (0::nat)"
begin
lemma "?t = ae_apply (0::nat)" by (rule refl)
end

(*40*)
experiment
  fixes x :: nat
  abbrevs ?y = "x + 1"
begin

lemma experiment_before: "?y = x + 1" by (rule refl)

definition experiment_value where "experiment_value = ?y"

lemma experiment_after: "?y = x + 1" by (rule refl)

end

ML_val \<open>
  Abbrevs_Test.unbound \<^theory> "y" \<^verbatim>\<open>term "?y"\<close>;
  Abbrevs_Test.like \<^theory> \<^verbatim>\<open>term "Suc True"\<close>
    \<^verbatim>\<open>experiment fixes x :: nat abbrevs ?y = "Suc True" begin\<close>
\<close>


section \<open>Syntax, printing and ML interface\<close>

(*41; the named long statement in row 6 also covers 42.*)
ML_val \<open>
  val variable = Abbrevs_Test.exact \<^theory>;
  val _ = variable "Outer syntax error: schematic variable expected,\nbut quoted string \"?y\" was found"
    \<^verbatim>\<open>lemma abbrevs "?y" = "True" shows True\<close>;
  val _ = variable "Outer syntax error: schematic variable expected,\nbut symbolic identifier _ was found"
    \<^verbatim>\<open>lemma abbrevs _ = "True" shows True\<close>;
  val _ = variable "Outer syntax error: keyword \"=\" expected,\nbut schematic variable ?a was found"
    \<^verbatim>\<open>lemma abbrevs ?f ?a = "True" shows True\<close>
\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val raw = Parse.read_embedded ctxt (Thy_Header.get_keywords' ctxt) Parse_Spec.abbrevs
    (Input.string \<^verbatim>\<open>?v = "0" and ?w.2 = "True"\<close>);
  val _ = Abbrevs_Test.check "standalone parser" (map fst raw = [("v", 0), ("w", 2)]);
  val groups = Expression.check_abbrevs ctxt
    [map (apsnd (Syntax.parse_term ctxt)) raw, [(("u", 0), Syntax.parse_term ctxt "id")]];
  val _ = Abbrevs_Test.check "group boundaries" (map length groups = [2,1]);
  val bs = map (apsnd Term.close_schematic_term) (flat groups);
  val t = Syntax.parse_term ctxt "((?v::nat), (?v::int), ?w.2)" |> Expression.expand_abbrevs bs;
  val _ = Abbrevs_Test.check "independent uses"
    (Syntax.check_term ctxt t aconv \<^term>\<open>((0::nat), (0::int), True)\<close>);
  val _ = (case Exn.result (Expression.check_abbrevs ctxt) [[(("u",0), Free ("j", HOLogic.natT))]] of
      Exn.Res _ => error "Accepted an unfixed free in check_abbrevs"
    | Exn.Exn exn => Abbrevs_Test.check "shared RHS check"
        (Abbrevs_Test.message exn = "Extra variable on rhs: \"j\""))
\<close>

(*43, 44*)
ML_val \<open>
  val ctxt = \<^context>;
  val t = \<^term>\<open>(x::nat) + 1\<close>;
  val y = Var (("y", 0), HOLogic.natT);
  val elem: Element.context_i = Element.Abbrevs [(("y", 0), t)];
  val printed =
    Element.pretty_ctxt ctxt elem
    |> the_single
    |> Pretty.unformatted_string_of
    |> Protocol_Message.clean_output;
  val _ = Abbrevs_Test.check ("43: " ^ printed)
    (printed = "abbrevs ?y = \"x + 1\"");

  fun eq u = HOLogic.mk_Trueprop (HOLogic.mk_eq (u, t));
  val fixes: Element.context_i = Element.Fixes [(Binding.name "x", SOME HOLogic.natT, NoSyn)];
  val assumes: Element.context_i = Element.Assumes [((Binding.name "h", []), [(eq y, [])])];
  val shows: Element.statement_i = Element.Shows [(Binding.empty_atts, [(eq y, [])])];
  val (concl, ctxt') = Expression.cert_statement [fixes, elem, assumes] shows ctxt;
  val prop = fst (the_single (snd (the_single concl)));
  val prem = Thm.prop_of (the_single (Assumption.local_prems_of ctxt' ctxt));
  val _ = Abbrevs_Test.check "44: assumption" (prem aconv eq t);
  val _ = Abbrevs_Test.check "44: conclusion" (prop aconv eq t);
  val _ = Abbrevs_Test.check "44: binding" (Variable.expand_binds ctxt' y aconv t);

  val extra: Element.context_i = Element.Abbrevs [(("s", 0), Free ("j", HOLogic.natT))];
  val _ =
    (case Exn.result (Expression.cert_declaration ([], []) I [extra]) ctxt of
      Exn.Res _ => error "Accepted an unfixed free in a certified declaration"
    | Exn.Exn exn =>
        Abbrevs_Test.check "33c: certified declaration"
          (Abbrevs_Test.message exn = "Extra variable on rhs: \"j\""));
\<close>


section \<open>Types of imported bindings\<close>

(*A hidden type of an imported term stays apart from the inferred type of an argument.*)
locale ae_rigid_pair = fixes k :: nat abbrevs ?p = "(k, UNIV :: 'a set)"
  assumes h: "(UNIV :: 'a set) = UNIV"
locale ae_rigid_sub = fixes x :: 'b assumes h: "(UNIV :: 'a set) = UNIV"
sublocale ae_rigid_sub < ae_rigid_pair k for k by unfold_locales simp
ML_val \<open>
  val reject = Abbrevs_Test.type_error \<^theory>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_rigid_sub + assumes "(0::nat, UNIV :: 'a set) = (0, UNIV :: nat set)"\<close>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_rigid_sub + assumes "?p 0 = (0, UNIV :: nat set)"\<close>;
  val _ = reject \<^verbatim>\<open>locale bad = ae_rigid_sub + ae_notes + assumes "?p 0 = (0, UNIV :: nat set)"\<close>;
  val _ = reject
    \<^verbatim>\<open>interpretation ae_rigid_rw x rewrites "?p = UNIV" + ae_bool True + ae_sets "UNIV :: 'a set" for x\<close>;
  val _ = reject
    \<^verbatim>\<open>interpretation ae_rigid_rw x rewrites "?p = UNIV" + ae_bool True + ae_sets "?p" for x\<close>
\<close>
locale ae_rigid_use = ae_rigid_sub + ae_notes + assumes h': "?p 0 = (0, UNIV :: 'a set)"
locale ae_rigid_plain = ae_rigid_sub + assumes h': "(0::nat, UNIV :: 'a set) = (0, UNIV :: 'a set)"
ML_val \<open>Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_rigid_use\<close> \<^locale>\<open>ae_rigid_plain\<close>\<close>

locale ae_same_sets = fixes A B :: "'s set"
context
begin
interpretation ae_rigid_rw x rewrites "?p = UNIV" + ae_bool True +
  ae_same_sets "?p" "UNIV :: 'a set" + ae_nat_param x for x
  by (unfold_locales, simp_all)
end

(*The hidden type of an actual argument is shared with a schematic binding.*)
locale ae_fun = fixes f :: "nat \<Rightarrow> nat"
sublocale ae_fun < ae_number "f n" for n .
locale ae_fun_erased = ae_fun "\<lambda>_. card UNIV" +
  abbrevs ?d = "?c"
  assumes h: "?c = 0" and k: "?d = 0"
begin
lemma "?c = 0" by (rule h)
lemma "?d = 0" by (rule k)
end
locale ae_fun_kept = ae_fun "\<lambda>n. n + card UNIV" + assumes h: "?c 0 = 0"
begin
lemma "?c 0 = 0" by (rule h)
end

(*An unused binding does not fix the sorts of the arguments of its import.*)
locale ae_holder = fixes x :: "'a::{}"
sublocale ae_holder < ae_number n for n .
locale ae_late_sort = ae_holder "x::'t" for x + assumes h: "(x::'t::ord) = x"
locale ae_late_sort_plain = fixes x :: "'t::ord" assumes h: "x = x"
locale ae_late_prop = ae_holder x for x + assumes h: "PROP x"
locale ae_late_prop_plain = fixes x :: "prop" assumes h: "PROP x"
ML_val \<open>
  Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_late_sort\<close> \<^locale>\<open>ae_late_sort_plain\<close>;
  Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_late_prop\<close> \<^locale>\<open>ae_late_prop_plain\<close>
\<close>
locale ae_pair_param = fixes p :: 'a and n :: nat abbrevs ?r = "(p, n)"
locale ae_pair_holder = fixes x :: 'a
sublocale ae_pair_holder < ae_pair_param x n for n .
locale ae_late_sort_used = ae_pair_holder "x::'t" for x +
  assumes "(x::'t::ord) = x" and "?r 3 = (x, 3)"

(*Private types with the same name are independent.*)
ML_val \<open>
  val ctxt = \<^context>;
  fun nil_at i = Const (\<^const_name>\<open>Nil\<close>, HOLogic.listT (TVar (("'a", i), \<^sort>\<open>type\<close>)));
  val p = Term.close_schematic_term (HOLogic.mk_prod (nil_at 0, nil_at 1));
  val t = Syntax.parse_term ctxt "?p :: nat list * int list"
    |> Expression.expand_abbrevs [(("p", 0), p)];
  val _ = Abbrevs_Test.check "independent private types"
    (Syntax.check_term ctxt t aconv \<^term>\<open>([] :: nat list, [] :: int list)\<close>)
\<close>
locale ae_private = fixes n :: nat abbrevs ?p = "\<lambda>y. n"

(*Only an equation that is a rewrite rule after export changes the bindings for later
  instances and clauses; types of "for" variables inferred.*)
locale ae_img = fixes A :: "'a set" and f :: "'a \<Rightarrow> 'b" abbrevs ?dom = "id A"
locale ae_set_obs = fixes S :: "'c set" abbrevs ?seen_set = S
locale ae_hidden_eq = fixes f :: "'a \<Rightarrow> 'b" abbrevs ?k = "id True"
locale ae_two_univs = fixes S :: "'a set"
  abbrevs ?all = "id (UNIV :: 'a set)" and ?c = "card (id (UNIV :: bool set))"
locale ae_card_obs = fixes n :: nat abbrevs ?seen = n

(*a "for" variable and a type that only the right-hand side has*)
context
begin
interpretation ae_img A f rewrites ae_dom_eq: "?dom = {x \<in> A. f x = f x}" +
  ae_set_obs "?dom" for A f by simp
lemma "?seen_set = ?dom" by (rule refl)
lemma "?dom = id" by (rule refl)
end

(*the same, and a later instance determines the type*)
context
begin
interpretation ae_img A f rewrites "?dom = {x \<in> A. f x = f x}" +
  ae_set_obs "?dom" + ae_sets A for A f by simp
lemma "?seen_set = (id :: nat set \<Rightarrow> nat set)" by (rule refl)
end

(*a variable that only the equation mentions*)
context
begin
interpretation ae_hidden_eq f rewrites "?k = (z \<or> True)" + ae_bool_obs "?k" for f z by simp
lemma "?seen = id True" by (rule refl)
end

(*the same constant at an unrelated type*)
context
begin
interpretation ae_two_univs S rewrites "?all = S \<union> UNIV" + ae_card_obs "?c" for S by simp
lemma "?seen = card (id (UNIV :: bool set))" by (rule refl)
end

(*ae_two_zeros without the type of x*)
context
begin
interpretation ae_two_zeros x rewrites "?a = (if x = x then 0 else 0)" +
  ae_nat_param x + ae_int_obs "?b" for x by simp
lemma "?seen = id (0::int)" by (rule refl)
end

(*a later clause mentions the variables again; the binding is not used*)
context
begin
interpretation ae_img A f rewrites "id A = {x \<in> A. f x = f x}" +
  ae_nat_param 0 rewrites "id {x \<in> A. f x = f x} = {x \<in> A. f x = f x}" for A f by simp_all
end

(*a right-hand side with a type of its own*)
interpretation ae_private "0::nat"
    rewrites "(0::nat) = card (UNIV :: 'a::finite set) - card (UNIV :: 'a set)"
  + ae_nat_param "?p (0::nat)"
  by unfold_locales simp

(*in later instances a variable of an equation stands only for itself*)
locale ae_op = fixes f :: "nat \<Rightarrow> nat" abbrevs ?fv = "f 1"
context
begin
interpretation ae_op Suc rewrites "Suc n = n + 1" + ae_last "?fv" for n by simp
lemma "(?fv, ?r) = (1 + 1, Suc 1)" by (rule refl)
end
context
begin
interpretation ae_op Suc rewrites "\<And>n. Suc n = n + 1" + ae_last "?fv" by simp
lemma "(?fv, ?r) = (1 + 1, 1 + 1)" by (rule refl)
end

(*a variable fixed outside the expression is no extra variable: the equation is a rewrite rule*)
context
  fixes g :: "'c \<Rightarrow> 'd"
begin
interpretation ae_img A g rewrites "?dom = {x \<in> A. g x = g x}" + ae_set_obs "?dom" for A
  by simp
lemma "?seen_set = ?dom" by (rule refl)
lemma "?dom = (\<lambda>A. {x \<in> A. g x = g x})" by (rule refl)
end

(*the same forms in a proof and in a sublocale*)
lemma True
proof -
  interpret ae_img A f rewrites "?dom = {x \<in> A. f x = f x}" + ae_set_obs "?dom" for A f
    by simp
  have "?seen_set = ?dom" by (rule refl)
  show ?thesis ..
qed

locale ae_img_user = fixes B :: "nat set"
sublocale ae_img_user < ae_img A f rewrites "?dom = {x \<in> A. f x = f x}" +
  ae_set_obs "?dom" for A f by simp
context ae_img_user
begin
lemma "?seen_set = ?dom" by (rule refl)
end

(*Rewrites follow a type that a later instance determines inside an argument.*)
locale ae_id_bind = fixes b :: bool abbrevs ?e = "id b"
context
begin
interpretation ae_id_bind "length xs = 0" rewrites ae_len_eq: "?e = (length xs = 0)" +
  ae_natl xs + ae_bool_obs "?e" for xs by simp
lemma "?seen = ?e" by (rule refl)
lemma "?seen = (\<lambda>xs::nat list. length xs = 0)" by (rule refl)
end

(*Once its type is known, an instance is redundant: the name is the enclosing one again.*)
locale ae_list_bind = fixes xs :: "'a list" abbrevs ?l = xs
locale ae_list_obs = fixes zs :: "nat list" abbrevs ?m = zs
lemma True
proof -
  interpret ae_list_bind "[] :: nat list" .
  let ?l = "[7] :: nat list"
  interpret ae_list_bind "[]" + ae_natl "?l" + ae_list_obs "?l" .
  have "(?r, ?m, ?l) = ([], [7], [7])" by (rule refl)
  interpret ae_list_bind "[]" + ae_natl "?l" + again: ae_list_obs "?l" rewrites "rev ?l = ?l"
    by simp_all
  show True by (rule TrueI)
qed

(*An argument can use an enclosing name that this or a later instance binds.*)
locale ae_again = fixes k :: nat abbrevs ?n = "k + 1"
locale ae_again_src = fixes j :: nat abbrevs ?n = "j * 2"
locale ae_again_arg = fixes a :: nat abbrevs ?arg = a
locale ae_again_poly = fixes x :: 'a abbrevs ?p = x
locale ae_sides = fixes l r :: nat abbrevs ?lhs = l and ?rhs = r
context ae_again
begin
interpretation nx: ae_again "?n" .
lemma "?n = k + 1 + 1" by (rule refl)
end
sublocale ae_again_src < ae_again "?n" .
context ae_again_src
begin
lemma "?n = j * 2" by (rule refl)
end
context abbrevs ?n = "7::nat"
begin
interpretation ae_again_arg "?n" + ae_again 3 .
lemma "(?arg, ?n) = (7, 3 + 1)" by (rule refl)
end
lemma
  fixes a b :: nat
  assumes h: "a = b"
  shows "a + 1 = b + 1" (is "?lhs = ?rhs")
proof -
  interpret ae_sides ?lhs ?rhs .
  have "(?lhs, ?rhs) = (a + 1, b + 1)" by (rule refl)
  show ?thesis using h by simp
qed
lemma
  abbrevs ?p = "[]"
  shows True
proof -
  interpret c1: ae_again 0 .
  interpret c2: ae_again "?n" .
  have "?n = 0 + 1 + 1" by (rule refl)
  interpret ae_again_poly "(?p :: nat list, ?p :: int list)" .
  have "?p = ([] :: nat list, [] :: int list)" by (rule refl)
  show True by (rule TrueI)
qed

(*The second abbreviation ae_twice prevents activation before the rewrites clause is read.*)
locale ae_dup_const = fixes k :: nat begin abbreviation "ae_twice == k + k" end
locale ae_dup_bind = ae_dup_const + abbrevs ?p = "k"
context
begin
interpretation ae_dup_const 1 .
interpretation ae_dup_bind "id 1" rewrites ae_fallback_eq: "?p = 1" by simp_all
lemma "id (1::nat) = 1" by (rule ae_fallback_eq)
lemma "?p = (1::nat)" by (rule refl)
end
context abbrevs ?p = "7::nat"
begin
interpretation ae_dup_bind 1 .
interpretation ae_dup_bind "id 1" rewrites ae_fallback_eq2: "?p = 1" by simp_all
lemma "id (1::nat) = 1" by (rule ae_fallback_eq2)
lemma "?p = (1::nat)" by (rule refl)
end

(*A binding does not change the sorts of the type variables of its context.*)
locale ae_zero_param = fixes x :: "'b::zero" abbrevs ?U = "UNIV :: 'a set"
  assumes h: "(UNIV :: 'a set) = UNIV"
context
begin
interpretation ae_zero_param x rewrites "id True = True" for x
  by (unfold_locales, simp_all)
end
context fixes x :: "'a::zero"
begin
interpretation ae_zero_param x by (unfold_locales, simp_all)
lemma "x = x" by (rule refl)
end
class ae_univ = abbrevs ?U = "UNIV :: 'a set"
class ae_univ_plain
locale ae_univ_sort = ae_univ + fixes d :: "'a::ord" assumes h: "d \<le> d"
  abbrevs ?W = "{x::'a. x \<le> d}"
locale ae_univ_sort_plain = ae_univ_plain + fixes d :: "'a::ord" assumes h: "d \<le> d"
  abbrevs ?W = "{x::'a. x \<le> d}"
ML_val \<open>Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_univ_sort\<close> \<^locale>\<open>ae_univ_sort_plain\<close>\<close>
locale ae_univ_body = ae_univ + fixes d :: "'a::ord"
begin
lemma "{x::'a. x \<le> d} = {x. x \<le> d}" by (rule refl)
end
context ae_univ_body
begin
lemma "{x::'a. x \<le> d} = {x. x \<le> d}" by (rule refl)
end
locale ae_univ_sub = fixes d :: "'a::ord"
sublocale ae_univ_sub < ae_univ by unfold_locales
context ae_univ_sub
begin
lemma "{x::'a. x \<le> d} = {x. x \<le> d}" by (rule refl)
end

(*A binding does not fix a type variable that no variable or assumption has.*)
locale ae_poly = fixes xs :: "'b list" abbrevs ?xs = xs and ?n = "length xs"
locale ae_poly_body = ae_poly "[]"
begin
fun ae_len :: "'a list \<Rightarrow> nat" where "ae_len [] = 0" | "ae_len (x # xs) = Suc (ae_len xs)"
lemma "ae_len [0::nat] = 1" by simp
lemma fixes x y :: "'a::order" shows "x \<le> y \<Longrightarrow> y \<le> x \<Longrightarrow> x = y" by (rule antisym)
lemma ae_self: "z = z" by (rule refl)
lemma "(0::nat) = 0" by (rule ae_self[where 'a = nat])
lemma "?n = length ?xs" by (rule refl)
end
context ae_poly_body
begin
lemma "ae_len [0::nat] = 1" by simp
lemma ae_self': "z = z" by (rule refl)
lemma "(0::nat) = 0" by (rule ae_self'[where 'a = nat])
end
lemma (in ae_poly_body) ae_self'': "z = z" by (rule refl)
lemma (in ae_poly_body) "(0::nat) = 0" by (rule ae_self''[where 'a = nat])
locale ae_univ_free = ae_univ + fixes n :: nat abbrevs ?kk = "card (UNIV :: 'a set)"
begin
lemma ae_self: "z = z" by (rule refl)
lemma "(0::nat) = 0" by (rule ae_self[where 'a = nat])
lemma "?U = (UNIV :: 'a set)" by (rule refl)
lemma "?kk TYPE(nat) = card (UNIV :: nat set)" by (rule refl)
end

(*An imported assumption fixes its type variables in the header, as in the body.*)
locale ae_asm = assumes fin: "finite (UNIV :: 'a set)" abbrevs ?n = "card (UNIV :: 'a set)"
locale ae_asm_ext = ae_asm + abbrevs ?m = "?n + 1"
begin
lemma "?m = ?n + 1" by (rule refl)
end
context ae_asm_ext
begin
lemma "?m = ?n + 1" by (rule refl)
end
locale ae_asm_child = ae_asm_ext + assumes "?m > 0"
locale ae_asm_class = finite + abbrevs ?m = "card (UNIV :: 'a set)" and ?e = "[]"
begin
lemma "?m = card (UNIV :: 'a set)" by (rule refl)
lemma "(?e, ?e) = ([] :: nat list, [] :: bool list)" by (rule refl)
end
locale ae_asm_sort = finite + fixes x :: "'a::order" abbrevs ?l = "{y::'a. y \<le> x}"

(*Definitions of an interpretation use the bindings; instances of the theory are redundant.*)
locale ae_reg_base = fixes k :: nat abbrevs ?n = "k + 1"
locale ae_reg_child = ae_reg_base + fixes m :: nat abbrevs ?m = "?n + m"
global_interpretation g: ae_reg_child 4 2 defines ae_reg_def = "(?n, ?m)" .
lemma "ae_reg_def = (4 + 1, 4 + 1 + 2)" unfolding ae_reg_def_def by (rule refl)
interpretation five: ae_reg_base 5 .
context abbrevs ?n = "7::nat"
begin
interpretation ae_reg_child 5 2 .
lemma "(?n, ?m) = (7::nat, 5 + 1 + 2)" by (rule refl)
end

(*Each argument sees the bindings of the instances before it.*)
locale ae_chain1 = fixes a :: nat abbrevs ?p = a
locale ae_chain2 = fixes b :: nat abbrevs ?p = "Suc b" and ?q = b
locale ae_chain3 = fixes c :: nat abbrevs ?s = c
locale ae_chain = ae_chain1 x + ae_chain2 "?p" + ae_chain3 "?p" for x +
  assumes h: "?p = Suc x \<and> ?q = x \<and> ?s = Suc x"
locale ae_chain_plain = ae_chain1 x + ae_chain2 x + ae_chain3 "Suc x" for x +
  assumes h: "Suc x = Suc x \<and> x = x \<and> Suc x = Suc x"
ML_val \<open>Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_chain\<close> \<^locale>\<open>ae_chain_plain\<close>\<close>
context ae_chain
begin
lemma "(?p, ?q, ?s) = (Suc x, x, Suc x)" by (rule refl)
end

(*A sort that only the second import determines*)
locale ae_sort_base = fixes x :: 'a abbrevs ?p = x
locale ae_sort_left = ae_sort_base + abbrevs ?p = "(x, x)"
locale ae_sort_right = ae_sort_base + assumes le: "x \<le> x"
locale ae_sort_diamond = ae_sort_left + ae_sort_right + assumes h: "fst ?p = x"
begin
lemma "?p = (x, x)" by (rule refl)
lemma "fst (x, x) = x" by (rule h)
end

(*One polymorphic binding at two types in arguments*)
locale ae_zero_bind = abbrevs ?z = "0"
locale ae_int_bind = fixes i :: int abbrevs ?i = i
locale ae_zero_uses = ae_zero_bind + ae_last "?z" + ae_int_bind "?z" +
  assumes h: "(?r, ?i) = (?z, ?z)"
begin
lemma "(0::nat, 0::int) = (0, 0)" by (rule h)
end

lemma True
proof -
  interpret ae_generic "3::nat" + ae_nat_param "?p" + ae_last "Suc ?p" .
  have "?r = Suc 3" by (rule refl)
  show True by (rule TrueI)
qed
locale ae_sub_chain = fixes z :: nat
sublocale ae_sub_chain < ae_generic z + ae_last "Suc ?p" .
context ae_sub_chain
begin
lemma "(?r, ?p) = (Suc z, z)" by (rule refl)
end
locale ae_header_def = ae_generic + fixes y defines y_def: "y \<equiv> (?p, ?p)" assumes h: "fst y = (0::nat)"
locale ae_header_def_plain = ae_generic + fixes y defines y_def: "y \<equiv> (x, x)" assumes h: "fst y = (0::nat)"
ML_val \<open>Abbrevs_Test.same_locale \<^theory> \<^locale>\<open>ae_header_def\<close> \<^locale>\<open>ae_header_def_plain\<close>\<close>

(*A class keeps its type and sort when its superclasses have bindings.*)
class ae_lin = linorder + abbrevs ?mx = "\<lambda>x y. if x \<le> y then y else x"
class ae_fin = finite + abbrevs ?n = "card (UNIV :: 'a set)"
class ae_lin_plain = linorder + assumes l: "(x :: 'a) = x"
class ae_fin_plain = finite + assumes f: "card (UNIV :: 'a set) = card (UNIV :: 'a set)"
class ae_lin_fin = ae_lin + ae_fin + assumes a: "(x :: 'a) = x"
class ae_lin_fin_plain = ae_lin_plain + ae_fin_plain + assumes a: "(x :: 'a) = x"
class ae_lin_fin_only = ae_lin + ae_fin
class ae_lin_fin_use = ae_lin + ae_fin + assumes a: "?mx (x :: 'a) x = x" and b: "?n > 0"
begin
lemma "(if (x::'a) \<le> x then x else x) = x" by (rule a)
lemma "card (UNIV :: 'a set) > 0" by (rule b)
end
ML_val \<open>Abbrevs_Test.same_locale \<^theory> \<^class>\<open>ae_lin_fin\<close> \<^class>\<open>ae_lin_fin_plain\<close>\<close>
class ae_sorted = assumes srt: "(x::'a::ord) = x" abbrevs ?W = "UNIV :: 'a set"
class ae_weaker = ord + fixes ae_weak_el :: 'a
context ae_weaker
begin
subclass ae_sorted by unfold_locales (rule refl)
end

(*Goals keep one type for each variable.*)
locale ae_eq_named = fixes x :: 'a abbrevs ?v = x assumes h: "x = x"
locale ae_eq_rigid = fixes x :: 'b abbrevs ?U = "UNIV :: 'a set"
  assumes h: "x = x" and fin: "(UNIV :: 'a set) = UNIV"
context
begin
interpretation ae_eq_named x rewrites "id x = x" for x
proof -
  show "ae_eq_named x" by unfold_locales (rule refl)
  show "id x = x" by simp
qed
interpretation ae_eq_rigid x rewrites "id x = x" for x
proof -
  show "ae_eq_rigid TYPE('a) x" by unfold_locales simp_all
  show "id x = x" by simp
qed
end

(*Declarations and goals equal those without abbrevs, or with the terms written out.
  Each locale ae_t* is followed by its counterpart ae_t*n without abbrevs.*)
locale ae_tP = fixes x :: 'a abbrevs ?u = x
locale ae_tPn = fixes x :: 'a
locale ae_tA = fixes x :: 'a abbrevs ?v = x begin abbreviation "ae_cA == (x, x)" end
locale ae_tAn = fixes x :: 'a begin abbreviation "ae_cA == (x, x)" end
locale ae_tR = fixes x :: 'b abbrevs ?U = "UNIV :: 'a set" assumes r: "finite (UNIV :: 'a set)"
locale ae_tRn = fixes x :: 'b assumes r: "finite (UNIV :: 'a set)"
locale ae_tS = fixes x :: 'b abbrevs ?S = "UNIV :: 'a set" assumes s: "finite (UNIV :: 'a set)"
begin abbreviation "ae_cS == (x, x)" end
locale ae_tSn = fixes x :: 'b assumes s: "finite (UNIV :: 'a set)"
begin abbreviation "ae_cS == (x, x)" end
locale ae_tT = abbrevs ?n = "card (UNIV :: 'a set)" assumes t: "finite (UNIV :: 'a set)"
locale ae_tTn = assumes t: "finite (UNIV :: 'a set)"
locale ae_tZ = fixes z :: 'a and x :: 'c abbrevs ?z = "(x, z)" begin abbreviation "ae_cZ == (z, x)" end
locale ae_tZn = fixes z :: 'a and x :: 'c begin abbreviation "ae_cZ == (z, x)" end
locale ae_tO = fixes x :: "'b::zero" abbrevs ?O = "UNIV :: 'a set" assumes o: "finite (UNIV :: 'a set)"
locale ae_tOn = fixes x :: "'b::zero" assumes o: "finite (UNIV :: 'a set)"
locale ae_member = fixes S :: "'s set" and e :: 's
ML_val \<open>
  val thy = \<^theory>;
  val A = "(UNIV :: 'a set)";
  (*locale, arguments, binding, its term*)
  val bases =
   [("ae_tP", "x", "?u", "x"), ("ae_tA", "x", "?v", "x"), ("ae_tR", "x", "?U", A),
    ("ae_tS", "x", "?S", A), ("ae_tT", "", "?n", "(card " ^ A ^ ")"), ("ae_tZ", "z x", "?z", "(x, z)")];
  (*Beside a parameter of type 'a, the term written out would have the sort of that 'a.*)
  val sorted = ("ae_tO", "x", "?O", A);
  fun imports bs = map single bs @
    filter_out (fn [a, b] => a = b | _ => false) (map_product (fn a => fn b => [a, b]) bs bs);

  fun result get text = Option.map get (try (Abbrevs_Test.run thy) text);
  fun locale_spec st =
    let
      val thy' = Toplevel.theory_of st;
      val name = Locale.intern thy' "ae_result";
    in
      (map #1 (Locale.params_of thy' name), the_list (#1 (Locale.specification_of thy' name)))
    end;
  fun same_spec specs = eq_option (eq_pair (op =) (eq_list (op aconv))) specs;
  fun goal st = Thm.prop_of (#goal (Proof.raw_goal (Toplevel.proof_of st)));
  val plain_const = perhaps (try (unsuffix "n"));
  val plain = Term.map_aterms (fn Const (c, T) => Const (plain_const c, T) | a => a);
  fun same_goal (a, b) = eq_option (op aconv) (apply2 (Option.map plain) (a, b));

  fun compare get same (text, text') =
    let val (a, b) = apply2 (result get) (text, text') in
      Abbrevs_Test.check ("different from its counterpart:\n" ^ text ^ "\n" ^ text') (same (a, b));
      is_some a
    end;

  fun header (tail, tail') ls =
    let fun text s e = "locale ae_result = " ^ space_implode " + " (map (fn (l, _, _, _) => l ^ s) ls) ^ e
    in (text "" tail, text "n" tail') end;
  val unused = ["", " + assumes \"x \<in> (UNIV :: 'a set)\"", " + fixes S :: \"'a set\" assumes \"x \<in> S\"",
    " + assumes \"x = (0::nat)\""];
  fun used (_, _, v, t) =
    let
      fun tails u = [" + assumes \"" ^ u ^ " = " ^ u ^ "\"", " + ae_member \"{" ^ u ^ "}\"",
        " + ae_member \"{" ^ u ^ "}\" x for x", " + assumes \"" ^ u ^ " = (UNIV :: nat set)\""];
    in tails v ~~ tails t end;
  val headers =
    maps (fn ls => map (fn e => header (e, e) ls) unused) (imports (sorted :: bases)) @
    maps (fn ls => map (fn e => header e ls) (maps used ls)) (imports bases);
  val headers_ok = map (compare locale_spec same_spec) headers;

  fun interpretation rewrites tail ls =
    let
      fun inst s (l, args, _, _) =
        l ^ s ^ " " ^ args ^ (if rewrites then " rewrites \"id True = True\"" else "");
      fun text s = "interpretation " ^ space_implode " + " (map (inst s) ls) ^ tail ^ " for x z S";
    in (text "", text "n") end;
  val goals = imports (sorted :: bases) |> maps (fn ls =>
    map_product (fn r => fn e => interpretation r e ls) [false, true] ["", " + ae_member \"S :: 'a set\" x"]);
  val goals_ok = map (compare goal same_goal) goals;
  (*Both outcomes occur: no common error refuses all of them.*)
  fun both oks = exists I oks andalso exists not oks;
  val _ = Abbrevs_Test.check "accepted and refused" (both headers_ok andalso both goals_ok)
\<close>

end
