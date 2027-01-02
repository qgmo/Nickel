/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.builder.literal;

import it.unimi.dsi.fastutil.objects.*;
import moe.qingu.nickel.command.builder.INodeBuilder;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.node.functional.PermitNode;
import moe.qingu.nickel.command.node.literal.LiteralsNode;
import org.apache.commons.lang3.tuple.Pair;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.Arrays;
import java.util.Objects;
import java.util.Set;
import java.util.function.Predicate;

import static moe.qingu.nickel.command.node.functional.PermitNode.*;

/**
 * @author QiguaiAAAA
 */
public class LiteralsNodeBuilder<SOURCE, BACKGROUND, SELF extends LiteralsNodeBuilder<SOURCE, BACKGROUND, SELF>>
        implements INodeBuilder<SOURCE, BACKGROUND, LiteralsNode<SOURCE, BACKGROUND>> {
    protected final Object2ReferenceMap<String, INodeBuilder<? super SOURCE,? super BACKGROUND,
            ? extends ICommandNode<? super SOURCE,? super BACKGROUND>>> literal2NodeMap = new Object2ReferenceOpenHashMap<>();
    protected final Reference2ReferenceMap<INodeBuilder<?,?,?>, Predicate<? super CommandContext<? extends SOURCE>>>
            node2predicateMap = new Reference2ReferenceOpenHashMap<>();
    protected @Nullable INodeBuilder<? super SOURCE,? super BACKGROUND,
            ? extends ICommandNode<? super SOURCE,? super BACKGROUND>> defaultChild = null;
    protected @Nonnull Predicate<? super CommandContext<? extends SOURCE>> funcCheckPermission = PermitNode.PERMIT_ALL;

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF fallback(@Nonnull final INodeBuilder<? super SOURCE,? super BACKGROUND,
            ? extends ICommandNode<? super SOURCE,? super BACKGROUND>> nodeBuilder) {
        defaultChild = nodeBuilder;
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF fallback(@Nonnull final String name) {
        final @Nullable INodeBuilder<? super SOURCE,? super BACKGROUND,
            ? extends ICommandNode<? super SOURCE,? super BACKGROUND>> node = literal2NodeMap.get(name);
        if (node != null) defaultChild = node;
        else throw new IllegalArgumentException(name);
        return (SELF) this;
    }

    @Nonnull
    public LiteralsChoiceInnerBuilder when(@Nonnull final String literal){
        return new LiteralsChoiceInnerBuilder(literal);
    }

    @Nonnull
    public LiteralsChoiceInnerBuilder when(@Nonnull final String... literals){
        return new LiteralsChoiceInnerBuilder(literals);
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF require() {
        this.funcCheckPermission = PERMIT_ALL;
        return (SELF) this;
    }

    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF require(@Nonnull final Predicate<? super CommandContext<? extends SOURCE>> funcCheckPermission) {
        if(this.funcCheckPermission == REJECT_ALL) return (SELF) this;
        this.funcCheckPermission = combinePredicates(this.funcCheckPermission,funcCheckPermission);
        return (SELF) this;
    }

    @Nonnull
    @Override
    public LiteralsNode<SOURCE, BACKGROUND> build() {
        final Reference2ObjectOpenHashMap<INodeBuilder<? super SOURCE,? super BACKGROUND,
                ? extends ICommandNode<? super SOURCE,? super BACKGROUND>>, ObjectOpenHashSet<String>> node2literals =
                new Reference2ObjectOpenHashMap<>();

        literal2NodeMap.forEach((l, n)->{
            final @Nonnull ObjectOpenHashSet<String> set = node2literals.computeIfAbsent(n,
                    k -> new ObjectOpenHashSet<>());
            set.add(l);
        });

        final Reference2ReferenceOpenHashMap<INodeBuilder<?,?,?>, ICommandNode<? super SOURCE,? super BACKGROUND>> build2built =
                new Reference2ReferenceOpenHashMap<>();

        final @Nonnull Reference2ObjectOpenHashMap<ICommandNode<? super SOURCE,? super BACKGROUND>, Set<String>> build2literals =
                node2literals.entrySet().stream()
                .map(e -> {
                    final ICommandNode<? super SOURCE,? super BACKGROUND> built = e.getKey().build();
                    build2built.put(e.getKey(), built);
                    return Pair.of(built, e.getValue());
                })
                .collect(Reference2ObjectOpenHashMap::new,
                        (map, pair)->
                        map.put(pair.getLeft(), pair.getRight()),
                        (a,b) -> {});

        final @Nonnull Reference2ReferenceOpenHashMap<ICommandNode<? super SOURCE,? super BACKGROUND>,
                Predicate<? super CommandContext<? extends SOURCE>>> node2predicates = buildPermissionMap(build2built);

        final @Nullable ICommandNode<? super SOURCE, ? super BACKGROUND> childNode;
        if(defaultChild != null){
            if(build2built.containsKey(defaultChild)) childNode = build2built.get(defaultChild);
            else childNode = defaultChild.build();
        }else childNode = null;
        final LiteralsNode<SOURCE, BACKGROUND> node = new LiteralsNode<>(build2literals, node2predicates, childNode);
        node.setChecker(funcCheckPermission);

        return node;
    }

    @Nonnull
    protected Reference2ReferenceOpenHashMap<ICommandNode<? super SOURCE,? super BACKGROUND>,
            Predicate<? super CommandContext<? extends SOURCE>>> buildPermissionMap(
                    final @Nonnull Reference2ReferenceOpenHashMap<INodeBuilder<?,?,?>,
                    ICommandNode<? super SOURCE,? super BACKGROUND>> build2built){
        return node2predicateMap.entrySet().stream()
                .map(e -> Pair.of(build2built.get(e.getKey()), e.getValue()))
                .filter(e -> e.getLeft() != null)
                .collect(Reference2ReferenceOpenHashMap::new,
                        (map, pair)->
                                map.put(pair.getLeft(),pair.getRight()),
                        (a,b)->{});
    }

    /**
     * 司马 OpenJDK 的 javac 写了一个 bug，导致这里不能用 CRTP
     * 不然 javac 有 bug，类型推断会炸
     * ecj就没这个问题
     * 疑似为 <a href="https://bugs.openjdk.org/browse/JDK-8203340">JDK-8203340</a>
     */
    public class LiteralsChoiceInnerBuilder{
        protected final String[] names;
        protected Predicate<? super CommandContext<? extends SOURCE>> checker;

        protected LiteralsChoiceInnerBuilder(@Nonnull final String... literals){
            this.names = Objects.requireNonNull(literals);
            for(final String name: names) if(name.contains(" ") || name.isEmpty()) throw new IllegalArgumentException(name);
        }

        @Nonnull
        public LiteralsChoiceInnerBuilder require(@Nonnull final Predicate<? super CommandContext<? extends SOURCE>> funcCheckPermission) {
            if(this.checker == REJECT_ALL) return this;
            if(this.checker == null) this.checker = funcCheckPermission;
            else this.checker = PermitNode.combinePredicates(this.checker, funcCheckPermission);
            return this;
        }

        @Nonnull
        @SuppressWarnings("unchecked")
        public SELF then(@Nonnull final INodeBuilder<? super SOURCE,? super BACKGROUND,
                ? extends ICommandNode<? super SOURCE,? super BACKGROUND>> nodeBuilder){
            Arrays.stream(names).forEach(name -> literal2NodeMap.put(name,nodeBuilder));
            if(checker != null) node2predicateMap.put(nodeBuilder, checker);
            return (SELF) LiteralsNodeBuilder.this;
        }
    }
}
