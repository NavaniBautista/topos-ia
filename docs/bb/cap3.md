# Capítulo 3. Dinámica y homología (BB, pp. 45–94)

[← Capítulo 2](cap2.md) · [Índice](README.md) · [Capítulo 4 →](cap4.md)

El capítulo 3 es el corazón semántico de BB. Pregunta qué parte de la red interviene en una decisión de la salida (la
*variedad del gato*), cómo viajan las teorías entre capas, y cómo medir la **información semántica**: cuánto dice lo
que una capa expresa sobre lo que se pide a la salida. Para medirla, BB imitan la lectura cohomológica de la
entropía de Shannon (Baudot y Bennequin, 2015) y generalizan el contenido semántico de Carnap y Bar-Hillel (1952).

El capítulo tiene dos niveles, y aquí se separan. Lo que se puede decir **sobre datos**, con una red, muestras y
actividades, está en el núcleo y es exacto. Lo que BB dicen **en general**, para pilas cualesquiera, está en `BB/`,
casi siempre en un modelo explícito. Las dos versiones encuentran las mismas imprecisiones.

## 3.1 La variedad del gato (pp. 45–47)

**Qué dicen BB.** En el folclor del aprendizaje profundo, la *variedad del gato* es el conjunto de entradas para las
que la red dice «hay un gato». BB la construyen con categorías. Una proposición `P_out` sobre la entrada se lee en la
salida como una función `P` de las actividades de salida a `{0, 1}`. Se agregan a la red unas capas terminales: una
que junta las salidas, una con dos estados y peso `P`, y una última con un solo estado que vale 1. Entonces «el
espacio de las secciones de `X^w₊` se identifica naturalmente con el espacio de las secciones de `X^w` cuya salida
cumple `P_out`» (p. 45). Es un límite, una cohomología de grado 0 (3.2), y en general no es un producto de
condiciones capa por capa: es un invariante global (p. 46).

**En Lean** (`BB/CatManifold.lean`). Exactamente eso: las secciones de la red extendida son las secciones de la red
original cuya salida cumple `P` (`extEquiv`). Con las entradas fijas hay a lo más una (`ext_subsingleton`), y hay una si
y sólo si el funcionamiento, que es único, afirma `P`:

```lean
theorem ext_nonempty_iff (P : OutAct (G := G) E → Bool) (ξ₀ : ∀ b, E b) (h₀ : IsSection f w ε ξ₀) :
    Nonempty (ExtSection f w ε P) ↔ P (outOf ξ₀) = true
```

Así que la variedad del gato, vista en las entradas, es el conjunto de entradas cuyo funcionamiento termina en «sí».
**Demostrado.**

**Con datos.** Una proposición sobre lo que ve una salida es decidida por todo punto arriba de esa salida:

```lean
theorem decided_of_output {o y : X G} (h : o ≤ y) (S : Set (Loc N.f N.w o)) :
    Decided N y (obs N o ⁻¹' S)
```

En la red del XOR del seminario, la capa de fusión decide su propio resultado, `d xor n`, aunque ninguna entrada lo
decida por separado (`XorNet.decided_merge`). Es la sesión 5 del seminario ([GUIA.md](../GUIA.md), §5.8).

**La actividad espontánea** (§3.2, p. 47). BB proponen cambiar el producto en las tangs por otros mapas, con fuentes
internas, para modelar redes con actividad propia, como las del cerebro. Es una propuesta, sin enunciados.

## 3.2 Teorías que viajan entre capas (pp. 48–59)

### Las notaciones de BB

En una flecha `U → U′` del sitio, BB llaman `π^★` al mapa que lleva las proposiciones de `U′` a `U` y `π_★` al que
las regresa, con `π^★ ⊣ π_★` (p. 51). Son los `λ` y `τ′` del capítulo 2. Ojo: en la notación usual, `f^★` es la
imagen inversa; aquí `π^★` hace el papel de la imagen directa ([NOTACION.md](../NOTACION.md), «Choques»).

**Sobre datos**, con `x ≤ y`: `π_★` es la inclusión del lenguaje de `x` en el de `y`, y `π^★` es la saturación en `x`
(`sat`). La hipótesis fuerte (2.30), `π^★π_★ = Id`, siempre vale (`image_preimage_realized`).

**En general** (`BB/Propagation.lean`), `π^★ ⊣ π_★` es una conexión de Galois entre álgebras de Heyting, y cada
resultado nombra las hipótesis que usa: (2.30) y que `π^★` preserve `⇒` o `¬`. El **modelo del Lema 2.4** es el
mismo que el de los datos: para un mapa sobreyectivo `f : X′ → X`, `π^★` es la imagen directa por `f` y `π_★` la
imagen inversa; ahí (2.30) vale (`lemma_2_4`).

### Los Lemas 3.1–3.3 (pp. 52–53)

**Qué dicen BB.** Para una proposición `P`, los monoides `A_P = {Q | P ≤ Q}` forman una pregavilla con `π^★` (Lema
3.1), y también las teorías que excluyen `P` (Lema 3.2, que es la Prop 3.3 de la p. 56). Con `π_★` forman
copregavillas sobre una subcategoría más chica (Lema 3.3).

**En Lean.**

* **Lema 3.1**: `lemma_3_1`, y sobre la subcategoría, `lemma_3_1_A'`. **Demostrado.**
* **Lema 3.2**: `lemma_3_2`, y su corolario, `cor_lemma_3_2`. **Necesita una hipótesis más**: el paso clave de la
  prueba es que `π^★` conmute con la negación. El Thm 2.1 lo da en grupoides, punto por punto, pero no para las
  proposiciones globales: en el ejemplo de `feedforward_global_inf_false`, la negación de «es el primer punto» es «es
  el segundo», cuya imagen es todo, mientras que la negación de la imagen de «es el primero» es vacía. En el modelo
  del Lema 2.4, donde valen (2.24) y (2.30), el lema es falso (`lemma_3_2_model_false`).
* **Sobre datos**, el paso de negación vale para `P` si y sólo si ningún estado está *mezclado*, es decir, ningún
  estado tiene a la vez muestras de `P` y de `¬P`, si y sólo si `P` está saturada (`neg_step_iff`;
  `decided_iff_neg_step` en una red). En versión graduada, la masa de las muestras en estados mezclados es un
  *defecto* que vale 0 justo cuando el paso vale (`defect_eq_zero_iff`, `truth_eq_one_iff`). Es simétrico en `P` y
  `¬P` (`defect_compl`), subaditivo (`defect_union_le`) y sólo puede crecer si los estados se hacen más gruesos
  (`defect_le_comp`).
* **Lema 3.3**: `lemma_3_3`. **Con una hipótesis implícita**: la prueba usa que `π_★⊥ = ⊥`, en la forma
  `π_★¬P = ¬π_★P`. No se sigue de (2.24), (2.30) y de que `π^★` sea de Heyting (`lemma_3_3_needs_bot`); sí vale si
  `π_★` es un morfismo de álgebras de Heyting, como en la propagación hacia atrás del Thm 2.1, y en el modelo del
  Lema 2.4.

### Condicionar una teoría: la Def 3.1 y las Props 3.1–3.2 (pp. 53–54)

**Qué dicen BB.** Condicionar una teoría `T` por una proposición `Q` es `T|Q = (Q ⇒ T)`, la teoría más grande que,
junto con `Q`, implica `T` (Def 3.1). Por ejemplo, condicionar «el paciente tiene neumonía» por «la radiografía
muestra una opacidad» da «si hay opacidad, hay neumonía». Condicionar es una acción del monoide `A_P` (Prop 3.1) y
preserva las teorías que excluyen `P` (Prop 3.2):

```lean
theorem prop_3_2 {P Q T : Ω} (hQ : P ≤ Q) (hT : T ⊓ P = ⊥) : cond T Q ⊓ P = ⊥
```

**En Lean.** En toda álgebra de Heyting (`BB/Semantic.lean`: `prop_3_1`, `prop_3_2`), y sobre datos, en el caso
booleano, donde `T|Q = ¬Q ∪ T` (p. 54; `CBH.cond_inter`, `CBH.cond_subset_compl`). **Demostrado.**

### El Thm 3.1 y la naturalidad (3.16) (pp. 54–55)

**Qué dicen BB.** Las funciones de las teorías, transportadas por `π^★`, forman una cogavilla de módulos sobre los
monoides transportados por `π_★` (Thm 3.1). La prueba descansa en una identidad, `π^★(π_★Q ⇒ T) = Q ⇒ π^★T`, la
misma del Lema 3.4. Y la naturalidad de la acción es la fórmula (3.16), `(π^★Q′).T = π^★[Q′.π_★T]`, que según BB
«vale bajo la hipótesis fuerte `π^★π_★ = Id`».

**En Lean.**

* **Thm 3.1**, con (2.30) y `π^★` preservando `⇒`:

  ```lean
  theorem thm_3_1 {γ : Type*} (hsec : ∀ T, l (u T) = T) (hhimp : ∀ x y, l (x ⇨ y) = l x ⇨ l y)
      (φ : β → γ) (Q : β) (T' : α) :
      φ (l (Semantic.cond T' (u Q))) = φ (Semantic.cond (l T') Q)
  ```

  También vale en el modelo del Lema 2.4, donde `π^★` no preserva `⇒` (`thm_3_1_model`), para los grupos sin hipótesis
  adicionales (`standard_groups`, `thm_3_1_groups`) y para los clasificadores de toda pila de grupoides
  (`thm_3_1_groupoid`). **Demostrado, en un modelo.**
* **Sobre datos**, la identidad de la prueba vale para toda `Q` del lenguaje de `x`:

  ```lean
  theorem sat_cond {x : X G} {Q : Set Ω} (hQ : Decided N x Q) (T : Set Ω) :
      sat N x (CBH.cond T Q) = CBH.cond (sat N x T) Q
  ```

* **(3.16): la hipótesis que nombran BB no es la que hace falta.** La fórmula se demuestra suponiendo, además de
  (2.30), que `π^★` preserva `⇒` (`eq_3_16`), y sin esa propiedad falla aun en el modelo del Lema 2.4, donde (2.30)
  vale (`eq_3_16_model_false`). Sobre datos se ve exactamente qué pide. (2.30) siempre vale, y (3.16) vale para toda
  teoría del lenguaje de `x` si y sólo si `x` decide `Q`, es decir, si `π_★π^★Q = Q`:

  ```lean
  theorem cond_natural_iff (x : X G) (Q : Set Ω) :
      (∀ T, Decided N x T → CBH.cond T (sat N x Q) = sat N x (CBH.cond T Q)) ↔ Decided N x Q
  ```

  Es la sesión 5 del seminario ([GUIA.md](../GUIA.md), §5.9).

La observación de la p. 55, que las teorías que implican `P` forman una cogavilla con `π_★`, es `remark_p55`.

### El funcionamiento semántico, otra vez: (3.22)–(3.24) y el acuerdo (pp. 57–59)

**Qué dicen BB.** El funcionamiento semántico de §2.3 es un mapa de las actividades a las teorías (3.22). La relación
(3.24) dice que «la transmisión lógica de las teorías expresadas por `U′` coincide con las teorías en `U` inducidas por
la transmisión neuronal de `U′` a `U`» (p. 57). En los experimentos, BB verificaron esa coherencia «sólo
aproximadamente, es decir, con alta probabilidad» (p. 58). Y concluyen: sin coherencia entre la dinámica y la lógica
hay dos variedades del gato, una dinámica y otra lógica; «en cierto sentido, sólo el acuerdo merece llamarse
semántica» (p. 59).

**Sobre datos.** La teoría que expresa un punto depende sólo del estado de la muestra (`theory_congr`): es el mapa
(3.22). La coherencia (3.24) es una identidad exacta:

```lean
theorem theory_coherent {x y : X G} (h : x ≤ y) (ω : Ω) :
    theory N x ω = theory N y ω ∩ {P | Decided N x P}
```

La coherencia aproximada que observan BB se mide con la verdad graduada, que crece hacia arriba (`truth_monotone`). Y
el acuerdo de la p. 59 tiene una respuesta precisa: la variedad lógica de `P` en `y` (las muestras cuya teoría en `y`
contiene `P`) es la variedad dinámica (las muestras de `P`) si y sólo si `y` decide `P`.

```lean
theorem agreement_iff (y : X G) (P : Set Ω) : {ω | P ∈ theory N y ω} = P ↔ Decided N y P
```

Arriba de una salida, el acuerdo vale para lo que esa salida decide (`decided_of_output`). El refinamiento de (3.22)
por una proposición `P`, «una foliación de las actividades» (p. 57), no está formalizado.

## 3.3 Información semántica: construcciones homológicas (pp. 59–73)

BB definen la información semántica como cohomología: las cocadenas son funciones de las teorías, y el monoide `A_P`
actúa por condicionamiento, `(Q.φ)(S) = φ(S|Q)`. Es el complejo bar (3.26)–(3.28) (`BB/InfoCohomology.lean`).

### Grado 0: la Prop 3.4 y una errata en (3.30) (p. 60)

**Qué dicen BB.** Un 0-cociclo es una función de las teorías que el condicionamiento no cambia (3.30). BB argumentan:
como `P ≤ ⊤` y «`S|⊤ = ⊤`», la función es constante, igual a su valor en `⊤`. La Prop 3.4 concluye que la cohomología
de grado 0 cuenta las componentes conexas, «las proposiciones transportadas desde la salida» (3.31).

**Errata.** `S|⊤ = (⊤ ⇒ S) = S`, no `⊤`:

```lean
theorem eq_3_30_false : ¬ ∀ S : Bool, cond S ⊤ = ⊤
```

**La conclusión es correcta**, por otro camino: condicionar por `P` en lugar de `⊤`. Si `S` excluye `P`, entonces
`P ⇒ S = ¬P` (`himp_eq_compl`), así que el valor constante es `φ(¬P)`, no `φ(⊤)`:

```lean
theorem prop_3_4 (P : Ω) {K : Type*} [AddCommGroup K] (φ : Θ P → K) (hφ : ∀ Q : AP P, Q • φ = φ)
    (S : Θ P) : φ S = φ ⟨Pᶜ, compl_inf_self P⟩
```

Y en global, `Ext⁰ = H⁰(Ã′_strict; K) = K^{π₀}`, como dice (3.31) (`prop_3_4_global`). **Demostrado, corregido.**

### Grado ≥ 1: las Props 3.5–3.6 (pp. 61–62)

**Qué dicen BB.** Todo cociclo de grado `n ≥ 1` es un coborde; el primitivo es (3.37). BB lo llaman «una decepción» y
le encuentran una moraleja: la información semántica refleja el valor de una teoría a la salida, que depende de
muchas cosas que la red no conoce (p. 62).

**En Lean.** El argumento sólo usa que `P` es **absorbente** en `A_P`: `Q ∧ P = P`. Para cualquier monoide con un
elemento absorbente por la derecha, (3.37) es un primitivo:

```lean
theorem acyclic {z : M} (hz : ∀ m, m * z = z) {n : ℕ} (φ : Cochain M V (n + 1)) (hφ : d φ = 0) :
    d (s z φ) = φ
```

`A_P` es un caso (`absorbing`), en una fibra (`prop_3_6`) y sobre toda la subcategoría, con familias naturales
(`s_natural_push`, `natural_d`, `prop_3_6_global`). Que el complejo bar calcule los `Ext` es estándar y no está
formalizado. Dos primitivos del mismo cociclo difieren en un cociclo (`remark_p61`).

**Una observación crítica.** La decepción no depende de la semántica: es automática. Todo monoide finito,
conmutativo e idempotente tiene un elemento absorbente (el producto de todos sus elementos), así que su cohomología es
acíclica en grado ≥ 1:

```lean
theorem acyclic_of_finite {N W : Type*} [CommMonoid N] [Finite N] [AddCommGroup W]
    [DistribMulAction N W] (hidem : ∀ m : N, m * m = m) {n : ℕ} (φ : Cochain N W (n + 1))
    (hφ : d φ = 0) : ∃ ψ, d ψ = φ
```

**Demostrado, en el modelo de las funciones de teorías.**

**Pero la cohomología de la información no es trivial en general.** Lo que vuelve acíclica a la de BB en global es
que el elemento absorbente `P` se transporta de un punto a otro (`prop_3_6_global`). En la cohomología de Shannon
(Baudot y Bennequin; Vigneaux) no pasa así. En cada variable `X`, las variables más gruesas forman un monoide con `X`
como elemento absorbente, y ahí la entropía es un coborde (`VigneauxSite.local_coboundary`); pero esos absorbentes
no se transportan, y en la estructura de información de una red la entropía no es un coborde
(`network_entropy_class_ne_zero`, la mitad fácil del teorema de Vigneaux; [GUIA.md](../GUIA.md), §7.6). La
decepción viene de que BB transportan `P`, no de la cohomología misma.

### Ambigüedad e información mutua: (3.43)–(3.48) (pp. 62–64)

BB interpretan los cociclos como una *ambigüedad* y una información mutua semántica, con una analogía cuántica. Son
interpretaciones, sin enunciados. **No formalizado.** El Lema 3.4 (3.52), p. 65, la naturalidad de la acción
monoidal, es `lemma_3_4`, con las hipótesis del Thm 3.1, y sobre datos, `sat_cond`.

### Carnap y Bar-Hillel: la concavidad (pp. 66–68)

**Qué dicen BB.** En 1952, Carnap y Bar-Hillel propusieron medir el *contenido* de una afirmación por lo que excluye:
«llueve» excluye todos los mundos sin lluvia. BB llaman **cóncava** a una función `ψ` de las teorías si, para `T ≤ T′`
y `Q ≥ P`, la doble diferencia (3.61)

`I_P(Q; T, T′) = ψ(T|Q) − ψ(T) − ψ(T′|Q) + ψ(T′)`

es positiva, y estrictamente cóncava si es estrictamente positiva. En el caso booleano, `ψ = −c`, con `c` el
contenido, es cóncava, y la doble diferencia «es cero cuando `T′ ∧ ¬Q ≤ T`» (3.62). Para que sea estrictamente
cóncava, BB proponen tomar el logaritmo (pp. 67 y 130), y de ahí sale su medida de información (3.63)–(3.64).

**En Lean** (`ToposIA/SemanticFunctioning.lean`, espacio de nombres `CBH`). Una teoría es el conjunto de muestras
donde vale, condicionar es `T|Q = ¬Q ∪ T` (`CBH.cond`), y el contenido es la medida de lo que se excluye
(`CBH.content`). La doble diferencia del contenido es exactamente una medida, y por eso es positiva:

```lean
theorem dd_content (p : Ω → ℝ) {Q T T' : Set Ω} (h : T ⊆ T') :
    dd (fun S => -content p S) Q T T' = m p (Qᶜ ∩ (T' \ T))
```

Vale 0 cuando `T′ ∧ ¬Q ≤ T`, como dicen BB (`CBH.dd_content_eq_zero`), y el logaritmo de la medida también es cóncavo
(`CBH.dd_log_nonneg`).

**Pero ninguna función es estrictamente cóncava.** Si `¬Q ≤ T ≤ T′`, condicionar por `Q` no cambia ni `T` ni `T′`, y
la doble diferencia es 0 para cualquier `ψ` (`CBH.dd_of_compl_subset`). Basta que `¬P` tenga dos puntos `a ≠ b`:
con `Q = ¬{a}`, `T = {a}` y `T′ = {a, b}`, aun leyendo la definición de la manera más generosa (`T < T′`, `Q ≠ ⊤`):

```lean
theorem not_strictConcave {P : Set Ω} {a b : Ω} (ha : a ∉ P) (hb : b ∉ P) (hab : a ≠ b)
    (ψ : Set Ω → ℝ) : ¬ StrictConcave P ψ
```

El logaritmo no escapa a esto, y la distancia semántica de la p. 77, que BB proponen bajo la hipótesis de concavidad
estricta, se queda sin esa hipótesis. **Demostrado: la concavidad simple; imposible: la estricta.**

**Un puente con Shannon.** No está en BB. Promediada sobre las muestras, la información de Carnap y Bar-Hillel de la
teoría que expresa una capa, `−log m(T)` (3.64), es la entropía de Shannon de los estados de la capa:

```lean
theorem mean_info_eq_entropy (p : Ω → ℝ) (y : X G) :
    ∑ ω, p ω * -log (CBH.m p (state N y ω)) = Hs p (states N y)
```

Por eso crece hacia arriba en la red (`mean_info_monotone`). Es la sesión 7 del seminario ([GUIA.md](../GUIA.md),
§7.7).

### La independencia y la comparación entre capas: (3.65)–(3.71) y el Lema 3.5 (pp. 68–73)

BB discuten la independencia inductiva de Carnap y Bar-Hillel, que con el logaritmo se vuelve aditividad (3.66), y
comparan capas mediante un coborde (3.71). **No formalizado.**

El **Lema 3.5** (p. 72) dice que las operaciones sobre `A′` son naturales si la counidad `π^★π_★` es la identidad. Su
prueba es la identidad (3.16), y el alias `BB.lemma_3_5` apunta a `eq_3_16`. Tiene la misma imprecisión: lo que hace
falta es que `π^★` preserve `⇒`. **En un modelo, con esa hipótesis.**

## 3.4 Construcciones homotópicas (pp. 73–94)

**Qué dicen BB.** En lugar de números, espacios: BB generalizan el complejo bar a conjuntos simpliciales de
teorías y proposiciones, y definen *espacios de información* como colímites homotópicos. Proponen una divergencia de
Kullback–Leibler semántica (pp. 76–77), que sería una distancia bajo la hipótesis de concavidad estricta, la que §3.3
muestra imposible. Lo que sí tiene enunciados es una **ecuación de Shannon no abeliana**: con `H_Q(S)` el espacio de
información de `Q` en la teoría `S`, el Lema 3.6 (3.132) y la Prop 3.7 (3.134), p. 85; la Prop 3.8, p. 86, dice que
los espacios definidos por `H_Q(S) = F(S|Q) \ F(S)` (3.139) la cumplen automáticamente.

**En Lean**, en el modelo de (3.139): los espacios son conjuntos, `↣` es la inclusión y `\` la diferencia. Las
ecuaciones valen con igualdad, no sólo salvo `∼`:

* el Lema 3.6 y la Prop 3.7: `lemma_3_6`, `prop_3_7`; en este modelo, la Prop 3.7 es el mismo enunciado que la 3.8;
* la Prop 3.8: `prop_3_8`, y la ecuación de Shannon (3.138):

  ```lean
  theorem shannon {X : Type*} (F : Ω → Set X) (hF : Monotone F) (Q Q' S : Ω) :
      H F (Q ⊓ Q') S \ H F Q S = H F Q' (cond S Q)
  ```

* la proposición sin número de la p. 86: la información mutua es simétrica y es la intersección de los dos espacios
  (`prop_3_141`).

**Una errata** en la observación de la p. 86: «entre más precisa es la teoría `S`, más grande es `H_Q(S)`», es
decir, `S ≤ S′` implica `H_Q(S′) ↣ H_Q(S)`. Falla en el modelo de la Prop 3.8:

```lean
theorem remark_p86_false : ∃ F : Fin 3 → Set (Fin 3), Monotone F ∧
    ∃ Q S S' : Fin 3, S ≤ S' ∧ ¬ H F Q S' ⊆ H F Q S
```

**El ejemplo de tres personas** (pp. 88–94): el ejemplo de Carnap y Bar-Hillel, con tres sujetos y sus atributos, 64
estados, el grupo `𝔖₃ × D₄` y tres *Ansätze* sobre la forma de los espacios de información. Son conjeturas. **No
formalizado.**

## Resumen del capítulo

| BB | Qué dice | En Lean | Estado |
|---|---|---|---|
| (3.1)–(3.4), pp. 45–46 | la variedad del gato es un límite | `extEquiv`, `ext_nonempty_iff`, `decided_of_output` | demostrado |
| §3.2, p. 47 | actividad espontánea | — | propuesta |
| Lema 3.1, p. 52 | monoides de proposiciones | `lemma_3_1` | demostrado |
| Lema 3.2 = Prop 3.3, pp. 52 y 56 | teorías que excluyen `P` | `lemma_3_2`, `lemma_3_2_model_false`, `neg_step_iff` | necesita `π^★¬ = ¬π^★` |
| Lema 3.3, p. 53 | copregavillas con `π_★` | `lemma_3_3`, `lemma_3_3_needs_bot` | usa `π_★⊥ = ⊥` sin decirlo |
| Def 3.1, Props 3.1–3.2, pp. 53–54 | condicionar | `prop_3_1`, `prop_3_2` | demostrado |
| Thm 3.1, p. 55 | cogavilla de módulos | `thm_3_1`, `thm_3_1_model`, `sat_cond` | demostrado, en un modelo |
| (3.16), p. 55 | naturalidad | `eq_3_16`, `eq_3_16_model_false`, `cond_natural_iff` | la hipótesis nombrada no basta |
| (3.24), p. 57; p. 59 | coherencia; el acuerdo | `theory_coherent`, `agreement_iff` | exactos sobre datos |
| Prop 3.4 y (3.30), p. 60 | grado 0 | `eq_3_30_false`, `prop_3_4`, `prop_3_4_global` | errata en (3.30); conclusión correcta |
| Props 3.5–3.6, p. 61 | acíclico | `acyclic`, `prop_3_6_global`, `acyclic_of_finite` | demostrado; es automático |
| Lema 3.4, p. 65 | naturalidad monoidal | `lemma_3_4` | en un modelo |
| (3.61)–(3.64), pp. 66–68 | concavidad del contenido | `CBH.dd_content`, `CBH.not_strictConcave` | la simple sí; la estricta es imposible |
| Lema 3.5, p. 72 | naturalidad sobre `A′` | `eq_3_16` | en un modelo |
| Lema 3.6, Props 3.7–3.8, pp. 85–86 | Shannon no abeliana | `lemma_3_6`, `prop_3_7`, `prop_3_8`, `shannon` | en el modelo de (3.139) |
| (3.141), p. 86 | información mutua | `prop_3_141` | en un modelo |
| observación, p. 86 | monotonía de `H_Q(S)` | `remark_p86_false` | errata |

[← Capítulo 2](cap2.md) · [Índice](README.md) · [Capítulo 4 →](cap4.md)
