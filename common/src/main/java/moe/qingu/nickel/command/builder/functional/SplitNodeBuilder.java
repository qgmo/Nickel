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

package moe.qingu.nickel.command.builder.functional;

import moe.qingu.nickel.command.exception.NickelTrailingException;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.command.claim.Claimer;
import moe.qingu.nickel.command.builder.INodeBuilder;
import moe.qingu.nickel.command.utils.CommandLogic;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.node.functional.SplitNode;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.function.BiConsumer;
import java.util.stream.Collectors;

import static moe.qingu.nickel.command.Nodes.N;

/**
 * {@link SplitNode}的构建器
 * @author QiguaiAAAA
 */
public abstract class SplitNodeBuilder<SOURCE, BACKGROUND, SELF extends SplitNodeBuilder<SOURCE, BACKGROUND, SELF>> {

    public static final CommandLogic<Object> DEFAULT_EXECUTE_FUNC_CHECKER = ctx -> {
        if(!ctx.input.isRemainingEmpty()){
            assert ctx.getCurrentBranch() != null;
            throw new NickelTrailingException(ctx.getCurrentBranch());
        }
    };

    private final List<ChoiceBuilder<?>> smarts = new ArrayList<>();
    private INodeBuilder<? super SOURCE,? super BACKGROUND, ? extends ICommandNode<? super SOURCE,? super BACKGROUND>> defaultBuilder;

    private SplitNodeBuilder(){}

    /**
     * 向{@link SplitNode}添加下一个智能节点
     * @param builder 智能节点的构建器
     * @return 一个 {@link ChoiceBuilder}。
     * 该构建器没有实现 {@link INodeBuilder<>}，以防止不小心将该构建器直接连接到父构建器的下方。也就是说，下方的写法是不允许的：
     * <blockquote><pre> then(smart().then(一个构建器)) </pre></blockquote>
     * 请在构建完这个子节点后调用 {@link ChoiceBuilder#done()} 方法以返回 {@link SplitNodeBuilder}。即：
     * <blockquote><pre> then(smart().then(一个构建器).done()) </pre></blockquote>
     * @param <T> 添加个节点类型
     */
    @Nonnull
    public <T extends ICommandNode<? super SOURCE,? super BACKGROUND>>
    ChoiceBuilder<T> append(@Nonnull final INodeBuilder<? super SOURCE,? super BACKGROUND, T> builder){
        final ChoiceBuilder<T> b = new ChoiceBuilder<>(Objects.requireNonNull(builder));
        smarts.add(b);
        return b;
    }

    /**
     * 定义当{@link SplitNode} 的所有智能节点匹配失败时，默认运行的逻辑。
     * 该方法会将默认节点设置为一个执行节点，并覆盖在此之前执行的 {@link #fallback(INodeBuilder)} 定义的构建器。
     * @param func 默认运行的逻辑。
     * @return {@link SplitNodeBuilder}自身
     */
    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF execute(@Nonnull final CommandLogic<? super SOURCE> func){
        defaultBuilder = N.execute(DEFAULT_EXECUTE_FUNC_CHECKER.then(func));
        return (SELF) this;
    }

    /**
     * 定义当{@link SplitNode} 的所有智能节点匹配失败时，默认的子节点，可以是任意 {@link ICommandNode} 的构建器 {@link INodeBuilder}。
     * 该方法会覆盖在此之前执行的 {@link #execute(CommandLogic)}
     * @param node 默认子节点的构建器
     * @return {@link SplitNodeBuilder}自身
     */
    @Nonnull
    @SuppressWarnings("unchecked")
    public SELF fallback(@Nonnull final INodeBuilder<? super SOURCE,? super BACKGROUND,
            ? extends ICommandNode<? super SOURCE,? super BACKGROUND>> node){
        defaultBuilder = node;
        return (SELF) this;
    }

    @Nonnull
    public SplitNode<SOURCE, BACKGROUND> build() {
        final List<SplitNode.Choice<SOURCE, BACKGROUND>> nodeList =
                smarts.stream()
                        .map(ChoiceBuilder::build)
                        .collect(Collectors.toList());
        return new SplitNode<>(nodeList ,defaultBuilder != null? defaultBuilder.build(): null);
    }

    public final class ChoiceBuilder<T extends ICommandNode<? super SOURCE,? super BACKGROUND>>{
        private final @Nonnull INodeBuilder<? super SOURCE,? super BACKGROUND, T> child;

        @Nullable Claimer<? super SOURCE> checker;

        private ChoiceBuilder(@Nonnull final INodeBuilder<? super SOURCE, ? super BACKGROUND, T> child) {
            this.child = child;
        }

        /**
         * 设置当前智能节点的匹配函数。
         * @see ICommandNode#claim(InputReader)
         * @param checker 一个匹配函数，用于智能分支节点根据尚未解析的参数和命令上下文匹配当前节点
         * @return {@link SplitNodeBuilder} 自身
         */
        @Nonnull
        @SuppressWarnings("unchecked")
        public SELF claimIf(@Nullable final Claimer<? super SOURCE> checker){
            this.checker = checker;
            return (SELF) SplitNodeBuilder.this;
        }

        /**
         * 完成当前子节点的构建，默认使用当前节点的认领，并返回智能分支节点的构建。
         * @return 返回最初的 {@link SplitNodeBuilder} 实例
         */
        @Nonnull
        @SuppressWarnings("unchecked")
        public SELF done(){
            return (SELF) SplitNodeBuilder.this;
        }

        @Nonnull
        private SplitNode.Choice<SOURCE, BACKGROUND> build() {
            final @Nonnull ICommandNode<? super SOURCE,? super BACKGROUND> t = Objects.requireNonNull(child).build();

            return new SplitNode.Choice<>(t, this.checker);
        }
    }

    public static final class Outer<S,B> extends SplitNodeBuilder<S,B,Outer<S,B>> implements INodeBuilder<S,B, SplitNode<S,B>>{}

    public static final class Inner<S,B, PARENT> extends SplitNodeBuilder<S,B,Inner<S,B, PARENT>> {

        private final @Nonnull PARENT parentBuilder;
        private final @Nullable BiConsumer<PARENT,? super Inner<S,B, PARENT>> onDone;

        public Inner(@Nonnull final PARENT parentBuilder) {
            this.parentBuilder = parentBuilder;
            onDone=null;
        }

        public Inner(@Nonnull final PARENT parentBuilder,
                     @Nonnull final BiConsumer<PARENT,? super Inner<S,B, PARENT>> onDoneFunc){
            this.parentBuilder = parentBuilder;
            this.onDone = onDoneFunc;
        }

        @Nonnull
        public PARENT done(){
            if(onDone != null) this.onDone.accept(parentBuilder,this);
            return parentBuilder;
        }

        @Deprecated
        @Nonnull
        @Override
        public SplitNode<S,B> build() {
            return super.build();
        }
    }
}
