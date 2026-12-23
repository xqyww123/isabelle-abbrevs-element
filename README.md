# abbrevs_element

Use `abbrevs` to name a term in an Isar statement without adding an assumption, a definition
or a constant. The name is also available in the proof.

```isabelle
lemma
  fixes x :: nat
  abbrevs ?y = "x + 1" and ?z = "x + 2"
  assumes h: "?y < n"
  shows "?z ≤ n"
  using h by simp
```

The left side of each clause is one schematic variable, not a pattern. Clauses joined by `and`
are simultaneous, like `let`. Use another `abbrevs` element if one abbreviation needs the other:

```isabelle
locale counter =
  fixes k :: nat
  abbrevs ?n = "k + 1"
begin

lemma first: "?n = k + 1" by (rule refl)

lemma successor:
  abbrevs ?n = "Suc ?n"
  shows "?n = Suc (k + 1)"
proof -
  show "?n = Suc (k + 1)" by (rule refl)
qed

lemma again: "?n = k + 1" by (rule refl)

end
```

The right side of the inner binding sees the outer `?n`. The inner `?n` is visible in the rest
of `successor` and its proof. It does not change the locale.

## Scope

- `abbrevs` is a context element, like `fixes` or `assumes`. Use the long form of a theorem
  statement, with `shows` or `obtains`. In a proof, use ordinary `let`.
- A binding in `context … begin` lasts until the matching `end`.
- A locale or class stores the bindings. Re-entering the target activates them again. Imports and
  local interpretations bring the bindings with them, with parameters instantiated. A global
  interpretation does not install a global term binding. An `experiment` uses a private locale;
  its bindings are available in the experiment, not after `end`.
- A prefix does not qualify a schematic variable: a later binding of the same name shadows an
  earlier one. For a class, Isabelle takes the superclasses in the order of their full names, not
  as written.
- The equations of a `rewrites` clause also apply to the bindings of its instance, in the body and
  in later instances of the same expression. In later instances the variables of an equation, and
  the type variables named for them, stand only for themselves. To rewrite other arguments there as
  well, write `"⋀x. f x = g x"` or `"f = g"`. As elsewhere in Isabelle, an equation does not apply
  if its right-hand side has a `for` variable or a type variable that its left-hand side lacks.
- Isabelle skips redundant locale instances, including those that the theory already interprets; a
  class without parameters always counts as such. A local interpretation does not bring the
  bindings of a skipped instance, also when it is a parent of the interpreted locale: use `let` in
  a proof, or `abbrevs` on a `context`. After `subclass` or `sublocale` its bindings appear when
  the target is opened again.
- The header uses the bindings available when it is read. If two instances become identical only
  after checking the header, the body may see a different binding. Isabelle does not revisit
  earlier expansions.
- In a `context`, `locale`, `class` or `experiment` declaration, fix the free variables on the
  right-hand side. Parameters of the declaration and variables already fixed outside it count.
  Unlike an assumption, a term binding cannot quantify over extra free variables.

## Reading and printing

Isabelle resolves names in the right-hand side at the clause. It substitutes the parsed term at
later uses before checking the statement. A binder at a use cannot capture a name in the term.
An `(is …)` pattern is not a use. Mentioning a name in an `assumes` or `defines` pattern ends
its early substitution after that element. Only a successful assignment by the matcher changes
the proof binding. If an argument disappears during matching, the proof can still see the old
binding even though the conclusion used an enclosing one. Use fresh pattern names to avoid this.
In HOL use `PROP ?H` for a meta-proposition.
When a notation has several readings, the parser checks each with the right-hand sides written in
at the uses, and gives Isabelle's ambiguity warning when one remains. Some bindings can still be
of any type there: one that a right-hand side mentions, and an imported one whose type the locale
expression gives. If the notation is then ambiguous, add a type at the use, e.g. `(?x :: nat)`.
In `obtains x where …`, rename `x` if it is also a free variable of a right-hand side used in
that clause and the clause has several readings.

The right-hand side must also make sense on its own, even if unused. When overloading cannot be
resolved, put a type on the right-hand side. In a class, for instance, write `"0 :: nat"` if you
mean natural zero rather than zero at the class type. An unused abbreviation cannot constrain the
type of a statement variable; give the type in `fixes` instead. An unbound schematic variable in
a right-hand side is an error, even in `schematic_goal`. The proof can use a polymorphic term
such as `"[]"` at several types, but type variables shared with the statement stay fixed.

As with `let`, the abbreviation disappears on input. It is not a constant `abbreviation` and this
feature does not fold it back when printing. The `abbrevs` section of a theory header still
specifies editor completions.

## Isabelle/ML

`Element.ctxt` has a new constructor, `Abbrevs of (indexname * 'term) list`. Code matching the
old constructors exhaustively needs a case for it. An element returned by declaration preparation
is for activation: its terms can already contain generalised type variables.

While the header of an importing declaration is read, the `syntax_declaration` and `declaration`
functions of the imported locales neither see nor change its `abbrevs` bindings. They do so when
the body or an interpretation is activated.

- `Parse_Spec.abbrevs` parses one nonempty group of clauses, without the keyword.
- `Expression.parse_context ctxt bindings` is the context in which to parse terms that use the
  bindings. Each use can have its own type there. When the parser must choose a notation, it
  checks each reading with the bindings written in by `Expression.expand_abbrevs`.
- `Syntax_Phases.set_disambiguation f ctxt`: when a text has several readings, the parser checks
  each reading `t` as `f t`. Set `f` to what the caller does to a parsed term before checking it.
- `Expression.check_abbrevs ctxt groups` checks parsed groups in a fixed declaration context.
  Resolve earlier groups before calling it. It returns the checked groups without installing them.
- `Variable.bind_abbrev (xi, t)` installs a checked binding in a proof context, as the `abbrevs`
  element does. `Variable.bind_term` instead acts like `let`: it also declares the type variables
  of the term.
- `Expression.expand_abbrevs bindings t` replaces occurrences in a parsed term, not a pattern.
  Supply the selected inherited bindings in the current parameter space, with schematic arguments
  closed as for `Variable.bind_abbrev`. Each use gets a fresh instance of the binding's own types.

## Sources

The Isabelle sources a version of this package was made from, with this feature and the ones it is
built on, are a tag of [isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/abbrevs_element/<m>`, where `<m>` is the last number of the package's version.
For example, the tag for version `2026.0.1` is `Isabelle2026/abbrevs_element/1`.
