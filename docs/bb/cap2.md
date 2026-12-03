# Capítulo 2. Pilas (BB, pp. 20–44)

[← Capítulo 1](cap1.md) · [Índice](README.md) · [Capítulo 3 →](cap3.md)

Una red convolucional no trata igual a todas las funciones de sus capas: le importa que una imagen trasladada dé una
respuesta trasladada. El capítulo 2 pone esas invariancias en el topos. En lugar de un conjunto de actividades, cada
capa lleva una **fibra**, una categoría, que es un grupoide cuando la invariancia es un grupo de simetrías. Entre
capas hay funtores. Una familia así es una **pila** sobre el sitio de la red, y su topos es el de las pregavillas
sobre la categoría total, el **topos clasificante**.

El capítulo tiene cuatro partes:

* el caso de los grupos (§2.1);
* cómo circula la lógica entre las fibras: el Thm 2.1, que BB llaman «central» (§2.2);
* qué quiere decir que una red haga un análisis semántico: el funcionamiento semántico (§2.3);
* la teoría de homotopía de las pilas y su teoría de tipos de Martin-Löf (§2.4).

Las partes que tocan una red con datos (§2.1 y §2.3, y el Thm 2.1 sobre datos) están en el núcleo. Las pilas en
general están en `BB/`.

## 2.1 Grupoides e invariancia (pp. 20–23)

**Qué dicen BB.** «El ejemplo más célebre es el de las redes convolucionales»: las imágenes son, por naturaleza,
invariantes por traslaciones del plano, y a muchas capas se les impone respetar esa acción (p. 20). El topos de un
grupoide es booleano, de modo que la lógica ordinaria viene incluida, y sus átomos están hechos de los conjuntos
irreducibles con la acción del grupo (p. 21).

**En Lean** (`ToposIA/Invariance.lean`). Una capa con simetría es un conjunto con la acción de un grupo `K`. Sus
subobjetos, los subconjuntos invariantes, forman un álgebra de Boole (`invariantSets`), y sus átomos son las órbitas:

```lean
theorem isAtom_iff (S : invariantSets K α) : IsAtom S ↔ ∃ x, (S : Set α) = orbit K x
```

**El lado práctico.** BB dicen que ser compatible con la acción hace de la parte lineal una convolución (p. 20). Es
cierto, y con una cuenta precisa:

* una capa lineal es equivariante si y sólo si sus pesos cumplen `W (k y) (k x) = W y x` (`layer_equivariant_iff`);
* esos pesos son las funciones en las órbitas de `K` sobre los pares de neuronas, así que **el número de parámetros
  libres es el número de órbitas** (`finrank_invWeights`);
* para las traslaciones, las capas equivariantes son exactamente las convoluciones:

  ```lean
  theorem translation_invariant_iff_conv {A S : Type*} [AddGroup A] (W : A → A → S) :
      (∀ t y x, W (t + y) (t + x) = W y x) ↔ ∃ k : A → S, ∀ y x, W y x = k (-x + y)
  ```

En una imagen circular de `n` píxeles, una capa lineal general tiene `n²` pesos; una equivariante por traslaciones
tiene `n`, uno por cada desplazamiento `y − x`. Es el ahorro que hace posibles a las redes convolucionales.

No está en BB: en una red equivariante, lo que una capa decide sigue decidido después de mover las muestras con el
grupo (`decided_smul`).

**Estado.** Demostrado para grupos. La acción de una pila sobre otra, (2.1), p. 22, no está formalizada.

## 2.2 La lógica de una pila (pp. 23–32)

### El clasificador: la Prop 2.1 (p. 26)

**Qué dicen BB.** El topos de una pila tiene su propio objeto de valores de verdad, su clasificador. La Prop 2.1 dice
que se arma pegando los clasificadores `Ω_U` de las fibras con los mapas de transición `Ω_α`, fórmula (2.12).

**Errata.** El ejemplo más pequeño basta para verlo. Tome la red de dos capas, una que alimenta a la otra, con una
pila trivial: un solo punto en cada fibra. Su topos es el de las pregavillas sobre `0 → 1`, el «topos de los
Shadoks», como lo llaman BB (p. 38). En ese topos, una proposición en la capa de arriba tiene **tres** valores de
verdad: verdadera en las dos capas, verdadera sólo en la de abajo, o falsa en las dos (`three_sieves`). La fórmula
(2.12) da sólo dos, los de las fibras, porque las fibras son puntos. Como el clasificador es único salvo isomorfismo,
(2.12) no es el clasificador:

```lean
theorem prop_2_1_false' (c : Subobject.Classifier ((Fin 2)ᵒᵖ ⥤ Type)) :
    IsEmpty ((Functor.const (Fin 2)ᵒᵖ).obj Bool ≅ c.Ω)
```

Lo que falta en (2.12) son las cribas que contienen flechas de otras fibras. **Corregido**: el clasificador es la
pregavilla de las cribas de la categoría total (`prop_2_1_corrected`, que es el clasificador de Mathlib aplicado a la
categoría total; el contenido de la entrada es la identificación).

### Morfismos abiertos: la Prop 2.2 y los Lemas 2.1–2.3 (pp. 27–30)

**Qué dicen BB.** Si los funtores de transición son morfismos abiertos, la imagen inversa conmuta con todas las
operaciones del cálculo de predicados, así que una teoría en una capa «se puede leer y traducir en una capa más
profunda, en particular en las capas de salida» (Prop 2.2, pp. 27–28). Tres lemas dan casos en que eso pasa:

* **Lema 2.1** (p. 28): en el caso booleano, la imagen inversa es un morfismo de álgebras que conmuta con `∀`.
* **Lema 2.2** (p. 28): para un morfismo de grupos `G′ → G`, los subobjetos de un `G′`-conjunto se corresponden
  biyectivamente con los del `G`-conjunto inducido, con toda la lógica.
* **Lema 2.3** (p. 29): si el funtor de transición es una fibración, es un morfismo abierto.

**En Lean.**

* **Prop 2.2**, en álgebras de Heyting. Para una imagen inversa que preserva `∧` y tiene adjunto izquierdo, la
  reciprocidad de Frobenius equivale a preservar `⇒` (`open_iff_frobenius`, el criterio de Joyal y Tierney), y
  entonces transporta `∧`, `⇒`, `¬` y `∃` (`prop_2_2`). Es el cálculo proposicional y existencial de una capa leído en
  otra. **En un modelo.**
* **Lema 2.1**, para grupos: restringir a lo largo de `K′ → K` es una inclusión de álgebras de Boole
  (`invariantSets_le`), y `∃` y `∀` a lo largo de un mapa equivariante preservan la invariancia (`image_mem`,
  `forallImage_mem`). **Caso particular.**
* **Lema 2.2**: un isomorfismo de órdenes entre los subconjuntos invariantes de `X′` y los del conjunto inducido
  `G ×_{G′} X′` (`lemma_2_2`), que por eso preserva `⊤`, `⊥`, `∧`, `∨` y `⇒`. **Demostrado**, salvo los
  cuantificadores, que no están formalizados.
* **Lema 2.3**, en su forma lógica. A lo largo de una fibración, la imagen inversa preserva la implicación de los
  valores de verdad, que son los conjuntos de objetos cerrados hacia abajo:

  ```lean
  theorem lemma_2_3 (p : 𝒳 ⥤ 𝒮) [p.IsPreFibered] (S T : Set 𝒮) :
      p.obj ⁻¹' himp S T = himp (p.obj ⁻¹' S) (p.obj ⁻¹' T)
  ```

  Lo mismo vale para los subobjetos de *toda* pregavilla, así que se transportan fórmulas en cualquier contexto, no
  sólo valores de verdad (`subPullback_himp`). También vale la reciprocidad de Frobenius (`frobenius_sieves`). Eso es
  lo que «abierto» quiere decir para la lógica (Johnstone, *Elephant*, C3.1). La hipótesis hace falta: si un punto se
  incluye como el máximo de `0 < 1`, la inclusión no es una fibración y la imagen inversa no preserva `⇒`
  (`lemma_2_3_needs_fibration`). **Demostrado en su forma lógica**; el morfismo geométrico abierto no está en Mathlib.

### La propagación: el Lema 2.4 y el Thm 2.1 (pp. 30–31)

**Qué dicen BB.** En cada objeto `ξ′` de una fibra hay dos mapas entre los valores de verdad locales, que son las
cribas: `λ` empuja una criba a lo largo del funtor de transición, y `τ′` la jala de regreso. El **Lema 2.4** dice
que `λ` es adjunto izquierdo de `τ′` (2.24) y que `τ′` es una sección de `λ`: `λ ∘ τ′ = Id` (2.30). El **Thm 2.1**
(p. 31) dice:

1. si los funtores de transición son fibraciones, las fórmulas y su verdad se propagan por `λ′`, hacia atrás en la
   red, como la retropropagación. En cada objeto, eso lo hace `τ′`, la transpuesta de `λ′`;
2. si además son morfismos de grupoides, sobreyectivos en objetos y en flechas, la lógica también se propaga por
   `λ`, hacia adelante, como el funcionamiento;
3. y vale (2.30).

**En Lean** (`BB/StackLogic.lean`), en cada objeto, para cualquier funtor `p`:

* `λ ⊣ τ′` vale para todo funtor (`lemma_2_4_sieves`), y (2.30), para toda prefibración (`pushforward_pullback`);
* (1): si `p` es una prefibración, `τ′` preserva `⊤`, `⊥`, `∧`, `∨` y `⇒`: es un morfismo de álgebras de Heyting
  (`thm_2_1`). Sin la fibración falla (`feedback_needs_fibration`);
* (2): si las fibras son grupoides, `λ` es un isomorfismo de álgebras de Heyting con inverso `τ′`, porque en un
  grupoide toda criba es `⊥` o `⊤` (`thm_2_1_groupoid`, `feedforwardIso`). Vale para cualquier funtor entre
  grupoides: punto por punto no hace falta la sobreyectividad que piden BB;
* `thm_2_1_stack` dice lo mismo para toda una familia de funtores de transición.

**Dos precisiones sobre el alcance.**

* La propagación hacia adelante vale punto por punto, en el clasificador, y no para las proposiciones globales de
  una fibra. Si un funtor de grupoides pega dos puntos en uno, es sobreyectivo en objetos y en flechas, y aun así
  `λ` no preserva `∧`: las proposiciones «es el primer punto» y «es el segundo» no tienen nada en común, pero sus
  imágenes coinciden (`feedforward_global_inf_false`).
* La forma global de (2.30) necesita que el funtor sea sobreyectivo en objetos (`pushDown_preimage`), como BB
  advierten en la p. 30. Punto por punto basta la fibración.

**La Definición 2.1** (p. 31) llama *hipótesis estándar fuerte* a la conclusión del teorema, para usarla en §3 aunque
no haya fibraciones. En las pilas de grupoides no hay que suponerla: se deriva. Para cualquier funtor de grupoides,
`λ` y `τ′` cumplen todo lo que §3 usa (`strong_standard_groupoid`), y así el Thm 3.1 vale para los clasificadores de
toda pila de grupoides sin hipótesis adicionales (`thm_3_1_groupoid`). Para grupos, el Thm 2.1 es una igualdad de
álgebras de Boole cuando el morfismo es sobreyectivo (`invariantSets_eq_of_surjective`).

**El Thm 2.1 con datos** (`ToposIA/SemanticFunctioning.lean`). En una red con muestras, sea `x ≤ y`: `x` más abajo,
`y` más arriba. Los dos mapas de BB son concretos:

* `τ′` es la inclusión del lenguaje de `x` en el de `y`: lo que `x` decide, `y` también lo decide (`decided_mono`);
* `λ` es la saturación (`sat`): una proposición sobre las muestras baja a `x` como la menor proposición que `x`
  decide y que la contiene.

La ecuación (2.30) siempre vale entre actividades realizadas (`image_preimage_realized`), y una proposición baja de
`y` a `x` sin cambiar si y sólo si `x` la decide:

```lean
theorem travels_iff {x y : X G} (h : x ≤ y) (P : Set Ω) :
    obs N x ⁻¹' (Loc.res h '' (obs N y '' P)) = P ↔ Decided N x P
```

Es la sesión 5 del seminario ([GUIA.md](../GUIA.md), §5.9). **Demostrado**, en las cribas y sobre datos.

## 2.3 Teorías y funcionamiento semántico (pp. 32–35)

**Qué dicen BB.** Las pp. 32–33 recuerdan cómo se interpreta un lenguaje tipado en un topos (Lambek y Scott). Luego
viene la idea que el seminario toma de BB. Una red supervisada recibe, para cada entrada `ξ`, una teoría `T_out(ξ)`
que debe cumplir a la salida: unas proposiciones deben ser verdaderas y otras falsas. Un **funcionamiento semántico**
es una familia de cocientes `D_U` de las actividades de cada capa, con mapas `S_U : D_U → Θ_U` a las teorías, tales
que para cada entrada la teoría que expresa cada capa es coherente con `T_out(ξ)`, transportada en ambos sentidos
(definición, p. 34). En los experimentos de BB, el cociente sale de neuronas que saturan en pocos valores, cada uno
asociado a una proposición.

En la misma página BB proponen una **información lógica cruda**: el conjunto de las proposiciones que la actividad
de una capa predice, y como número, «la razón entre el número de proposiciones predichas y el número de decisiones
pedidas», promediada sobre las entradas.

**En Lean.** BB lo dejan como esbozo, sin teoremas. Sobre datos se vuelve preciso:

* el cociente más fino posible es el **estado** de una muestra en un punto `y`: las muestras que `y` no distingue de
  ella (`state`);
* la **teoría** que expresa `y` en la muestra `ω` son las proposiciones que `y` decide y que `ω` cumple (`theory`).
  Una proposición está en ella si y sólo si `y` la decide y todo el estado de `ω` la cumple (`mem_theory_iff`);
* la coherencia en ambos sentidos es exacta: si `x ≤ y`, la teoría en `x` es la de `y` restringida al lenguaje de `x`
  (`theory_coherent`);
* la actividad de `y` **predice** `P` en `ω` cuando todo el estado de `ω` cumple `P`, o todo lo cumple `¬P`
  (`predicts`). La información cruda es la definición de BB, palabra por palabra:

  ```lean
  def crudeInfo (y : X G) (D : Finset (Set Ω)) : ℝ :=
    ∑ ω, μ ω * ((D.filter (predicts N y ω)).card / D.card)
  ```

Es el promedio de las verdades graduadas de las decisiones pedidas (`crudeInfo_eq`, con `Graded.truth`). Crece hacia
arriba en la red (`crudeInfo_monotone`), y vale 1 exactamente cuando la capa decide todo lo que se pide:

```lean
theorem crudeInfo_eq_one_iff (hμ : ∀ ω, 0 < μ ω) (h1 : ∑ ω, μ ω = 1) (y : X G)
    {D : Finset (Set Ω)} (hD : D.Nonempty) :
    crudeInfo N μ y D = 1 ↔ ∀ P ∈ D, Decided N y P
```

**El aprendizaje semántico** (p. 35): «un flujo de transformaciones naturales entre objetos dinámicos `X^{w_t}` que
aumenta la información semántica». Ese flujo no está formalizado. Lo que hay es una pérdida que se puede entrenar y
cuyo signo dice si la capa decide (`decidedLoss_neg_iff_of_card`; [GUIA.md](../GUIA.md), sesión 9); que entrenar con
ella aumente la información semántica no está demostrado.

Es la sesión 5 del seminario (§5.6–5.8). **Demostrado sobre datos**: la definición de BB y su información cruda.

## 2.4 La categoría de modelos de una red y su teoría de tipos (pp. 35–43)

**Qué dicen BB.** Las pilas sobre una arquitectura dada, con fibras en una categoría `M` (grupoides, categorías),
forman una categoría de modelos cerrada de Quillen, que da a la vez una teoría de homotopía y una teoría de tipos
intensional; y las pilas en que la lógica circula libremente, las del Thm 2.1, son sus objetos fibrantes (p. 35). La
estructura que importa es la **inyectiva** (la izquierda de Lurie): las cofibraciones y las equivalencias se miden
capa por capa, y ser fibrante es una propiedad de extensión: `F` es fibrante si todo mapa `H → F` se extiende a lo
largo de toda cofibración trivial `H → H′`. Con `M` los conjuntos, las pruebas de BB toman por cofibraciones
triviales las inclusiones capa por capa, y eso es lo que se formaliza.

### Los casos pequeños: los Lemas 2.5–2.7 (pp. 38–39)

**Qué dicen BB.** Con `M` los conjuntos: en dos capas (los Shadoks), los objetos fibrantes son los mapas
sobreyectivos `F₀ → F₁` con `F₀` no vacío (Lema 2.5); en una confluencia, los pares cuyo mapa producto es sobreyectivo
(Lema 2.6); en una divergencia, los pares de mapas sobreyectivos (Lema 2.7). En una red de dos capas, ser fibrante
quiere decir que toda actividad de la capa de abajo viene de alguna de la capa de arriba.

Los nombres son los de la categoría de BB, que es el orden de la red con una flecha `x → y` cuando `x ≤ y`. En la
confluencia hay dos puntos debajo de uno, como una capa que alimenta a dos capas que no son fusiones; en la
divergencia, un punto debajo de dos, como una punta, que está debajo de su tang y de la capa que la calcula. Para
quien piensa en el flujo de los datos, los nombres van al revés.

**En Lean** (`BB/Lurie.lean`):

```lean
theorem lemma_2_5 (F : Arr) : F.Fibrant ↔ Nonempty F.A₀ ∧ Surjective F.a

theorem lemma_2_6 (F : Conf) : F.Fibrant ↔ Nonempty F.A₀ ∧ Surjective fun y => (F.a₁ y, F.a₂ y)

theorem lemma_2_7 (F : Div) : F.Fibrant ↔ Nonempty F.A₀ ∧ Surjective F.a₁ ∧ Surjective F.a₂
```

**Falta una hipótesis** en los Lemas 2.6 y 2.7: `F₀` no vacío. El Lema 2.5 la pone; los otros dos la omiten, y sin
ella el diagrama vacío sería fibrante. Basta extender a lo largo de la inclusión del vacío en un punto.

### El Thm 2.2 y su corolario (pp. 39–41)

**Qué dicen BB.** Sobre el orden de una red, con `M` cualquier categoría de modelos combinatoria, el Thm 2.2 describe
las fibraciones de la estructura inyectiva: en cada capa una fibración de `M`, que además lo sea a lo largo de cada
flecha y sea una *multifibración* en cada confluencia. El corolario (p. 40) dice cuáles son los objetos fibrantes.

**En Lean.** Con `M` los conjuntos, en todo orden finito, ser fibrante es que todo lo que es coherente debajo de un
punto se extienda al punto: el **mapa de emparejamiento** `F(x) → lim_{y<x} F(y)` es sobreyectivo.

```lean
theorem thm_2_2 [Finite P] (F : Psh P) : Fibrant F ↔ ∀ x, Function.Surjective (matching F x)
```

Los Lemas 2.5–2.7 son sus tres casos más pequeños (`thm_2_2_shadoks` es el primero). En los órdenes en forma de
árbol, donde cada punto debajo de `x` está debajo de exactamente una de sus cubiertas inferiores (BB piden «caminos
dirigidos únicos», p. 39), el límite es un producto (`thm_2_2_tree`). Para **cualquier categoría de modelos** `M` está
la forma de Reedy (`fibrant_iff_matching`, y `reedy` para cualquier clase de mapas que contenga las identidades), y el
corolario de BB con multifibraciones (`thm_2_2_cor`). **Demostrado.**

**Dos erratas en la versión relativa**, la de las fibraciones `F → F′`:

* las condiciones locales de BB no son necesarias: la identidad del diagrama vacío es una fibración, pero el vacío no
  cumple las condiciones (`thm_2_2_relative_necessity_false`);
* tampoco son suficientes: hay un `F` fibrante y un `φ : F → F′` sobreyectivo en cada capa que no es una fibración
  (`thm_2_2_relative_sufficiency_false`).

La Prop 2.3 (p. 38), que las fibraciones de la estructura izquierda son fibraciones en cada fibra, está en forma
abstracta: si cada punto da una adjunción cuyo adjunto izquierdo manda cofibraciones triviales en cofibraciones
triviales, toda fibración izquierda es una fibración en cada fibra (`prop_2_3`; la forma dual, `prop_2_3_dual`).
**En un modelo.**

### La teoría de tipos: el Lema 2.8 y el Thm 2.3 (pp. 41–43)

**Qué dicen BB.** El Lema 2.8 (p. 42): una fibración trivial canónica de `Cat` es una fibración geométrica. El Thm 2.3
(p. 42): sobre el orden de una red hay una estructura de Martin-Löf canónica, donde los contextos y los tipos son las
fibraciones geométricas de los funtores contravariantes a `Cat`. La prueba sigue a Arndt y Kapulkin: hacen falta las
sumas dependientes `Σ`, los productos dependientes `Π` y los tipos identidad.

**En Lean.** El Lema 2.8: un funtor pleno, fiel y sobreyectivo en objetos es una fibración de Grothendieck.

```lean
theorem lemma_2_8 (p : 𝒳 ⥤ 𝒮) [p.Full] [p.Faithful] (hp : ∀ R : 𝒮, ∃ b : 𝒳, p.obj b = R) :
    p.IsFibered
```

El Thm 2.3 está en el **modelo de los grupoides** (Hofmann y Streicher), donde las fibraciones son las isofibraciones
(`isIsofibration_iff_isPreFibered`):

* **sobre un punto** (`grpdML`): los tipos se componen (`Σ`) y son estables bajo sustitución; las cofibraciones
  triviales son estables bajo cambio de base a lo largo de una fibración (la condición (1) de Arndt y Kapulkin); `Π`
  con sus reglas β y η, que lo hacen el adjunto derecho de la sustitución, y que es otra vez un tipo; y los tipos
  identidad, con su eliminador `J` y la regla de cómputo estricta;
* **sobre el orden de la red** (`netML`): lo mismo para los diagramas de grupoides, con tipos *escindidos*, es decir,
  con levantamientos elegidos que conmutan con las restricciones. En un orden bien fundado, como el de una red, toda
  fibración de Reedy es escindida (`reedySplit`), así que `Π` y `J` valen para ellas (`reedy_pi_type`, `reedy_J`).

Para categorías en general, `Σ` está (`isFibered_comp`), y para `Π` la condición de Giraud y Conduché: una fibración
levanta factorizaciones, y los levantamientos forman una categoría conexa (`lift_factorization`,
`lift_factorization_connected`).

**No formalizado**: la versión con `Cat`, más allá de esas dos piezas, y la sintaxis de la teoría de tipos con su
interpretación, que es el contenido del teorema de Arndt y Kapulkin.

## 2.5 ¿Se puede clasificar? (pp. 43–44)

BB preguntan si existe un topos que clasifique esa teoría de tipos. Es una pregunta, sin enunciado.

## Resumen del capítulo

| BB | Qué dice | En Lean | Estado |
|---|---|---|---|
| pp. 20–21 | el topos de un grupoide es booleano; átomos = órbitas | `invariantSets`, `isAtom_iff` | demostrado para grupos |
| p. 20 | equivariante = convolución | `translation_invariant_iff_conv`, `finrank_invWeights` | demostrado |
| Prop 2.1, p. 26 | el clasificador se arma con los de las fibras | `prop_2_1_false'`, `prop_2_1_corrected` | errata y corrección |
| Prop 2.2, pp. 27–28 | abierto ⇒ la lógica se transporta | `open_iff_frobenius`, `prop_2_2` | en álgebras de Heyting |
| Lema 2.1, p. 28 | caso booleano | `invariantSets_le`, `forallImage_mem` | caso de los grupos |
| Lema 2.2, p. 28 | inducción de grupos | `lemma_2_2` | demostrado, salvo los cuantificadores |
| Lema 2.3, p. 29 | fibración ⇒ abierto | `lemma_2_3`, `subPullback_himp` | en su forma lógica; la hipótesis hace falta |
| Lema 2.4, p. 30 | `λ ⊣ τ′`, `λ ∘ τ′ = Id` | `lemma_2_4_sieves`, `pushforward_pullback` | demostrado |
| Thm 2.1, p. 31 | la lógica circula hacia atrás y hacia adelante | `thm_2_1`, `thm_2_1_groupoid` | demostrado en las cribas; hacia adelante, sólo punto por punto (`feedforward_global_inf_false`) |
| Thm 2.1 con datos | — | `travels_iff`, `image_preimage_realized` | demostrado |
| Def 2.1, p. 31 | hipótesis estándar fuerte | `strong_standard_groupoid` | derivada, en grupoides |
| p. 34 | funcionamiento semántico; información cruda | `theory`, `theory_coherent`, `crudeInfo` | demostrado sobre datos |
| Lemas 2.5–2.7, pp. 38–39 | fibrantes en dos y tres capas | `lemma_2_5`, `lemma_2_6`, `lemma_2_7` | demostrado; falta `F₀ ≠ ∅` en 2.6–2.7 |
| Thm 2.2 y corolario, pp. 39–41 | fibrantes sobre el orden de una red | `thm_2_2`, `thm_2_2_cor` | demostrado; dos erratas en la versión relativa |
| Prop 2.3, p. 38 | fibraciones en las fibras | `prop_2_3` | en forma abstracta |
| Lema 2.8, p. 42 | trivial ⇒ geométrica | `lemma_2_8` | demostrado |
| Thm 2.3, p. 42 | estructura de Martin-Löf | `grpdML`, `netML` | en el modelo de los grupoides |

[← Capítulo 1](cap1.md) · [Índice](README.md) · [Capítulo 3 →](cap3.md)
